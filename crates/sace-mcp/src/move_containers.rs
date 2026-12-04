//! `move_containers` / `plan_move_containers`: atomic bulk file moves planned by the language
//! adapter ([`LanguageAdapter::plan_move_containers`]) and staged here with the generic
//! container / symbol primitives. Language-agnostic: every language rule lives in the adapter.

use crate::{McpServer, str_param, tx_param};
use sace_engine::{
    CommitEngine, ContainerMoveRequest, DeferValidation, LanguageAdapter, MemberIndex, MovePlan,
    ObjectStore,
};
use sace_model::{Container, Diagnostic, Snapshot};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// `moves: [{from_path, to_path}, ...]` (non-empty, every path non-empty).
pub(crate) fn parse_moves(params: &Value) -> Result<Vec<ContainerMoveRequest>, String> {
    let items = params
        .get("moves")
        .and_then(Value::as_array)
        .ok_or("`moves` must be a non-empty array of {from_path, to_path}")?;
    if items.is_empty() {
        return Err("`moves` must be a non-empty array of {from_path, to_path}".into());
    }
    items
        .iter()
        .map(|m| {
            let from = str_param(m, "from_path").unwrap_or_default().trim();
            let to = str_param(m, "to_path").unwrap_or_default().trim();
            if from.is_empty() || to.is_empty() {
                return Err(format!("every move needs from_path and to_path, got {m}"));
            }
            Ok(ContainerMoveRequest {
                from_path: from.trim_start_matches("./").to_string(),
                to_path: to.trim_start_matches("./").to_string(),
            })
        })
        .collect()
}

impl McpServer {
    /// `tools/list` entries of the bulk-move tools.
    pub(crate) fn move_tool_schemas() -> Value {
        let moves = json!({
            "type": "array",
            "minItems": 1,
            "items": {
                "type": "object",
                "required": ["from_path", "to_path"],
                "properties": {
                    "from_path": { "type": "string", "description": "Container path (or a directory prefix the adapter expands)" },
                    "to_path": { "type": "string" }
                }
            }
        });
        json!([
            { "name": "move_containers", "description": "Atomic bulk file / namespace move: the adapter plans new paths + headers and every caller's rewritten imports / bodies; unless dry_run=true, all of it is staged in tx_id all-or-nothing. Returns the plan incl. advisory external_file_edits, dynamic_string_warnings, runtime_persistence_warnings to review before commit. Checked at commit / preview_tx; validate: true also checks now", "inputSchema": { "type": "object", "required": ["tx_id", "moves"], "properties": { "tx_id": { "type": "integer" }, "moves": moves, "dry_run": { "type": "boolean", "description": "Only return the plan; stage nothing" }, "validate": { "type": "boolean", "default": false } } } },
            { "name": "plan_move_containers", "description": "Dry run of move_containers against tx_id's base + staged edits; stages nothing", "inputSchema": { "type": "object", "required": ["tx_id", "moves"], "properties": { "tx_id": { "type": "integer" }, "moves": moves } } }
        ])
    }

    /// `move_containers {tx_id, moves, dry_run?}` (`plan_move_containers` forces `dry_run`).
    pub(crate) fn move_containers(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        params: &Value,
        force_dry_run: bool,
        failure_detail: &mut Option<Value>,
    ) -> Result<Value, String> {
        let tx_id = tx_param(params);
        let dry_run = force_dry_run
            || params
                .get("dry_run")
                .and_then(Value::as_bool)
                .unwrap_or(false);
        let validate = match params.get("validate") {
            None | Some(Value::Null) => false,
            Some(value) => value.as_bool().ok_or("`validate` must be a boolean")?,
        };
        let moves = parse_moves(params)?;
        let tx = self
            .commit_engine
            .active_tx(tx_id)
            .ok_or_else(|| format!("tx not found: {tx_id}"))?;
        let mut containers: BTreeMap<_, _> = store
            .list_containers_in_snapshot(&tx.base_snapshot_id, "")
            .map_err(|e| e.to_string())?
            .into_iter()
            .map(|c| (c.container_id.clone(), c))
            .collect();
        containers.extend(tx.container_writes.clone());
        containers.retain(|cid, _| !tx.deleted_containers.contains(cid));
        let language = sace_engine::router::move_language(containers.values(), &moves)?;
        let ids = containers
            .values()
            .filter(|c| c.language == language)
            .map(|c| c.container_id.clone())
            .collect();
        let overlay =
            CommitEngine::tx_overlay_containers(store, tx, &ids).map_err(|e| e.to_string())?;
        let plan = adapter.plan_move_containers(&overlay, &moves)?;
        let paths: BTreeSet<&str> = containers.values().map(|c| c.path_meta.as_str()).collect();
        for rename in &plan.container_renames {
            if paths.contains(rename.to_path.as_str()) {
                return Err(format!(
                    "`{}` -> `{}`: a container already exists at the target path",
                    rename.from_path, rename.to_path
                ));
            }
        }
        if dry_run {
            return Ok(json!({ "dry_run": true, "staged": false, "plan": plan }));
        }
        let checkpoint = self
            .commit_engine
            .checkpoint_tx(tx_id)
            .map_err(|e| e.to_string())?;
        // Every step stages through `DeferValidation` (#281): re-analysed and admitted by the
        // full repository policy as before, but never a per-symbol compiler run (a 44-crate
        // move ran one `cargo check` per moved symbol). The finished move is checked once
        // below only on `validate: true`; `commit` / `preview_tx` always check it.
        let staging = DeferValidation(adapter);
        let applied = self.apply_move_plan(store, &staging, tx_id, &overlay, &plan, failure_detail);
        // The whole language slice is not needed past staging: never hold it across a check.
        drop(overlay);
        let staged = match applied {
            Ok(staged) => staged,
            Err(e) => {
                let _ = self.commit_engine.restore_tx(checkpoint);
                return Err(format!("move_containers rolled back: {e}"));
            }
        };
        // What a `commit` would report now (intermediate per-step states see half moves).
        let diags = if validate {
            self.commit_engine
                .validate_staged(store, adapter, tx_id)
                .map_err(|e| e.to_string())?
        } else {
            Vec::new()
        };
        let mut out = json!({
            "dry_run": false,
            "staged": true,
            "plan": plan,
            "validated": validate,
            "advisory_diagnostics": diags,
        });
        if let (Value::Object(o), Value::Object(s)) = (&mut out, staged) {
            o.extend(s);
        }
        Ok(out)
    }

    /// Stage `plan` into `tx_id` (the caller restores the checkpoint on `Err`): per moved
    /// container a create at the new path, every live member moved there (with its rewritten
    /// body), then the old container deleted; per rewritten file its imports, then its bodies.
    fn apply_move_plan(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: u64,
        overlay: &Snapshot,
        plan: &MovePlan,
        failure_detail: &mut Option<Value>,
    ) -> Result<Value, String> {
        let by_path: BTreeMap<&str, &Container> = overlay
            .containers
            .values()
            .map(|c| (c.path_meta.as_str(), c))
            .collect();
        let index = MemberIndex::new(overlay);
        let moving: BTreeSet<&str> = plan
            .container_renames
            .iter()
            .map(|r| r.from_path.as_str())
            .collect();
        let mut step_diags: Vec<Diagnostic> = Vec::new();
        let mut moved = Vec::new();
        for r in &plan.container_renames {
            let old = by_path
                .get(r.from_path.as_str())
                .ok_or_else(|| format!("no container at `{}`", r.from_path))?;
            if by_path.contains_key(r.to_path.as_str()) {
                return Err(format!(
                    "`{}` -> `{}`: a container already exists at the target path",
                    r.from_path, r.to_path
                ));
            }
            let new_cid = Self::importer_ids(adapter, &r.to_path, None)
                .map_or_else(|| Self::default_container_id(&r.to_path), |(c, _)| c);
            let mut ctr = Container::new(
                new_cid.clone(),
                old.language.clone(),
                old.kind.clone(),
                r.to_path.clone(),
                old.ordering_sensitive,
            );
            ctr.external_imports = r
                .external_imports
                .clone()
                .unwrap_or_else(|| old.external_imports.clone());
            ctr.rehash();
            self.commit_engine
                .stage_create_container(store, tx_id, ctr)
                .map_err(|e| {
                    format!(
                        "create `{}`: {}",
                        r.to_path,
                        Self::policy_tool_error(failure_detail, &e)
                    )
                })?;
            let bodies: BTreeMap<&str, &str> = r
                .symbol_rewrites
                .iter()
                .map(|w| (w.symbol_id.as_str(), w.body.as_str()))
                .collect();
            let mut members = Vec::new();
            for sv in index.live(&old.container_id) {
                let mut next = sv.moved(new_cid.as_str());
                if let Some(body) = bodies.get(sv.symbol_id.as_str()) {
                    next.body = (*body).to_string();
                }
                if let Some(name) = plan.symbol_names.get(&sv.symbol_id) {
                    next.display_name.clone_from(name);
                }
                next.rehash();
                let touched: BTreeSet<String> = [old.container_id.clone(), new_cid.clone()]
                    .into_iter()
                    .collect();
                step_diags.extend(
                    self.commit_engine
                        .stage_write(store, adapter, tx_id, next, touched)
                        .map_err(|e| {
                            format!(
                                "move `{}`: {}",
                                sv.symbol_id,
                                Self::policy_tool_error(failure_detail, &e)
                            )
                        })?,
                );
                members.push(sv.symbol_id.clone());
            }
            step_diags.extend(
                self.commit_engine
                    .stage_delete_container(store, adapter, tx_id, old.container_id.clone(), false)
                    .map_err(|e| {
                        format!(
                            "delete `{}`: {}",
                            r.from_path,
                            Self::policy_tool_error(failure_detail, &e)
                        )
                    })?,
            );
            moved.push(json!({
                "from_path": r.from_path,
                "to_path": r.to_path,
                "old_container_id": old.container_id,
                "new_container_id": new_cid,
                "moved_symbols": members,
            }));
        }

        let mut rewritten = Vec::new();
        let mut header_changed_ctrs: Vec<String> = Vec::new();
        for f in &plan.file_rewrites {
            let ctr = by_path
                .get(f.path.as_str())
                .ok_or_else(|| format!("no container at `{}`", f.path))?;
            if moving.contains(f.path.as_str()) {
                return Err(format!(
                    "`{}` is both moved and rewritten in place; put its edits in container_renames",
                    f.path
                ));
            }
            let mut imports_changed = false;
            if let Some(imports) = &f.external_imports
                && *imports != ctr.external_imports
            {
                step_diags.extend(
                    self.commit_engine
                        .stage_update_container_imports(
                            store,
                            adapter,
                            tx_id,
                            ctr.container_id.clone(),
                            imports.clone(),
                        )
                        .map_err(|e| {
                            format!(
                                "imports of `{}`: {}",
                                f.path,
                                Self::policy_tool_error(failure_detail, &e)
                            )
                        })?,
                );
                imports_changed = true;
            }
            let mut symbols = Vec::new();
            for w in &f.symbol_rewrites {
                let tx = self
                    .commit_engine
                    .active_tx(tx_id)
                    .ok_or_else(|| format!("tx not found: {tx_id}"))?;
                let current = match tx.writes.get(&w.symbol_id) {
                    Some(staged) => staged.clone(),
                    None => overlay
                        .symbols
                        .get(&w.symbol_id)
                        .cloned()
                        .ok_or_else(|| format!("symbol not found: {}", w.symbol_id))?,
                };
                if !current.alive || current.container_id != ctr.container_id {
                    return Err(format!(
                        "`{}` is not a live member of `{}`",
                        w.symbol_id, f.path
                    ));
                }
                let name = plan.symbol_names.get(&w.symbol_id);
                if current.body == w.body && name.is_none() {
                    continue;
                }
                let mut next = current;
                next.body.clone_from(&w.body);
                if let Some(name) = name {
                    next.display_name.clone_from(name);
                }
                next.rehash();
                step_diags.extend(
                    self.commit_engine
                        .stage_write(store, adapter, tx_id, next, BTreeSet::new())
                        .map_err(|e| {
                            format!(
                                "rewrite `{}`: {}",
                                w.symbol_id,
                                Self::policy_tool_error(failure_detail, &e)
                            )
                        })?,
                );
                symbols.push(w.symbol_id.clone());
            }
            if imports_changed {
                header_changed_ctrs.push(ctr.container_id.clone());
            }
            rewritten.push(json!({
                "path": f.path,
                "container_id": ctr.container_id,
                "imports_changed": imports_changed,
                "rewritten_symbols": symbols,
            }));
        }
        let mut reanalyse = header_changed_ctrs;
        reanalyse.extend(
            moved
                .iter()
                .filter_map(|m| m["new_container_id"].as_str().map(ToString::to_string)),
        );
        let reanalysed = self.reanalyse_faces(store, adapter, tx_id, &reanalyse, failure_detail)?;
        Ok(json!({
            "reanalysed_symbols": reanalysed,
            "moved_containers": moved,
            "rewritten_files": rewritten,
            "intermediate_diagnostics": step_diags.len(),
        }))
    }

    /// A new header (moved container) or new imports can change the resolved face of members
    /// whose body did not change (`Post $p` now names the moved class), and `stage_write` only
    /// re-analyses versions whose body / refs / contract changed: analyse every live member of
    /// `containers` once against the fully staged overlay and re-stage those whose refs or
    /// contract moved, so commit validation never sees a stale contract.
    fn reanalyse_faces(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: u64,
        containers: &[String],
        failure_detail: &mut Option<Value>,
    ) -> Result<Vec<String>, String> {
        if containers.is_empty() {
            return Ok(Vec::new());
        }
        let seeds: BTreeSet<String> = containers.iter().cloned().collect();
        let now = self
            .commit_engine
            .tx_overlay_closure(store, tx_id, &seeds)
            .map_err(|e| e.to_string())?;
        let index = MemberIndex::new(&now);
        let mut out = Vec::new();
        for cid in containers {
            for &sv in index.live(cid) {
                let (refs, contract) = adapter
                    .analyze_symbol(&now, sv)
                    .map_err(|e| format!("re-analyse `{}`: {e}", sv.symbol_id))?;
                if refs == sv.refs && contract == sv.contract {
                    continue;
                }
                let mut next = sv.clone();
                next.refs = refs;
                next.contract = contract;
                next.rehash();
                self.commit_engine
                    .stage_write(store, adapter, tx_id, next, BTreeSet::new())
                    .map_err(|e| {
                        format!(
                            "re-stage `{}`: {}",
                            sv.symbol_id,
                            Self::policy_tool_error(failure_detail, &e)
                        )
                    })?;
                out.push(sv.symbol_id.clone());
            }
        }
        Ok(out)
    }
}
