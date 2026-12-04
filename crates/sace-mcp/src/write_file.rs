//! `write_file` (#240): stage a WHOLE file in one call. The adapter imports `content` exactly as
//! `sync_from_git` would, and the resulting canonical container + symbols are staged atomically:
//! a new file is created with the importer's ids; `overwrite: true` on an existing file stages
//! ONLY the symbols whose content or order changed, so untouched symbols keep symbol-level MVCC.

use crate::{McpServer, str_param, test_runner};
use sace_engine::{
    CommitEngine, CommitError, DeferValidation, InMemoryParseError, LanguageAdapter, ObjectStore,
    TxHandle,
};
use sace_model::{Container, ContainerId, Snapshot, SymbolId, SymbolVersion};
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

/// `fix_hint` of a `container_exists` refusal.
const EXISTS_HINT: &str =
    "File already exists; use edit(path, old, new) for targeted changes or set overwrite: true.";

/// Validated `write_file` arguments.
struct WriteFileRequest {
    tx_id: u64,
    path: String,
    content: String,
    overwrite: bool,
}

impl WriteFileRequest {
    /// Parse and validate the arguments: `Err((code, message))` on a missing or malformed one.
    fn parse(params: &Value) -> Result<Self, (&'static str, String)> {
        let invalid = |message: &str| ("invalid_params", format!("write_file: {message}"));
        let tx_id = params
            .get("tx_id")
            .and_then(Value::as_u64)
            .ok_or_else(|| invalid("tx_id is required"))?;
        let path = str_param(params, "path")
            .unwrap_or_default()
            .trim()
            .trim_start_matches("./")
            .to_string();
        sace_engine::validate_container_path(&path)
            .map_err(|error| ("invalid_path", format!("write_file: {error}")))?;
        let content = str_param(params, "content")
            .ok_or_else(|| invalid("content (the whole file text) is required"))?
            .to_string();
        let overwrite = match params.get("overwrite") {
            None | Some(Value::Null) => false,
            Some(value) => value
                .as_bool()
                .ok_or_else(|| invalid("overwrite must be a boolean"))?,
        };
        Ok(Self {
            tx_id,
            path,
            content,
            overwrite,
        })
    }
}

/// Why staging stopped (the tx is restored before it is reported).
enum Failure {
    /// An engine refusal (policy, scope collision, stage limit, ...).
    Commit(CommitError),
    /// A `write_file` refusal: `(code, message)`.
    Refused(&'static str, String),
}

impl From<CommitError> for Failure {
    fn from(error: CommitError) -> Self {
        Self::Commit(error)
    }
}

/// One existing (or tombstoned) record rewritten from its imported version.
struct Rewrite {
    next: SymbolVersion,
    /// Body / doc / visibility / name / kind / namespace / parent changed.
    content: bool,
    /// `order_rank` changed (the container's order is touched).
    rank: bool,
    /// A tombstone brought back to life (e.g. a file deleted earlier and written again).
    revived: bool,
}

/// Every write of one `write_file` call, computed before anything is staged.
#[derive(Default)]
struct Plan {
    path: String,
    container_id: ContainerId,
    language: String,
    /// The importer's container, for a new file.
    create_container: Option<Container>,
    /// New `external_imports` of an overwritten file whose header changed.
    imports: Option<Vec<String>>,
    deletes: Vec<SymbolVersion>,
    rewrites: Vec<Rewrite>,
    creates: Vec<SymbolVersion>,
    unchanged: Vec<SymbolId>,
    /// `{symbol_id, name, kind, namespace}` of the file's symbols, in file order.
    symbols: Vec<Value>,
}

/// Merge a machine-readable `code` (and an optional `fix_hint`) into the failed call's result.
fn fail(detail: &mut Option<Value>, code: &str, hint: Option<&str>, error: String) -> String {
    let mut extra = match detail.take() {
        Some(Value::Object(map)) => map,
        _ => Map::new(),
    };
    extra.insert("code".into(), json!(code));
    if let Some(hint) = hint {
        extra.insert("fix_hint".into(), json!(hint));
    }
    *detail = Some(Value::Object(extra));
    error
}

/// The `code` reported for an engine refusal.
fn commit_error_code(error: &CommitError) -> &'static str {
    match error {
        CommitError::PolicyDenied(_) => "policy_denied",
        CommitError::StageLimitExceeded { .. } => "stage_limit",
        CommitError::InvalidPath(_) => "invalid_path",
        _ => "stage_failed",
    }
}

/// The live container owning `path` at `tx.base + staged`, if any.
fn existing_container(
    store: &dyn ObjectStore,
    tx: &TxHandle,
    path: &str,
) -> Result<Option<Container>, String> {
    if let Some(staged) = tx
        .container_writes
        .values()
        .find(|c| c.path_meta == path && !tx.deleted_containers.contains(&c.container_id))
    {
        return Ok(Some(staged.clone()));
    }
    let Some(cid) = store
        .find_container_by_path_in_snapshot(&tx.base_snapshot_id, path)
        .map_err(|e| e.to_string())?
    else {
        return Ok(None);
    };
    Ok(McpServer::staged_container(store, tx, &cid)?.filter(|c| c.path_meta == path))
}

/// The partial snapshot `import_files` yields for a checkout holding exactly `files`, parsing
/// `path` (`files[path]`): in memory through [`LanguageAdapter::parse_in_memory`], and only when
/// the adapter reports [`InMemoryParseError::RequiresDisk`] (an external sidecar) by writing
/// `files` to a scratch root and importing `path` there.
pub(crate) fn parse_file(
    adapter: &dyn LanguageAdapter,
    files: &BTreeMap<String, String>,
    path: &str,
) -> Result<Snapshot, String> {
    let content = files.get(path).map_or("", String::as_str);
    match adapter.parse_in_memory(path, content) {
        Ok(snapshot) => return Ok(snapshot),
        Err(InMemoryParseError::Failed(error)) => return Err(error),
        Err(InMemoryParseError::RequiresDisk) => {}
    }
    let scratch = test_runner::ScratchDir::create()?;
    for (rel, text) in files {
        sace_engine::validate_container_path(rel).map_err(|e| e.to_string())?;
        let file = scratch.path().join(rel);
        if let Some(parent) = file.parent() {
            fs::create_dir_all(parent).map_err(|e| format!("scratch directory: {e}"))?;
        }
        fs::write(&file, text).map_err(|e| format!("scratch file: {e}"))?;
    }
    adapter.import_files(&scratch.path().to_string_lossy(), &[path.to_string()])
}

/// Import `content` as `path` through the adapter (in memory, or in a scratch root when the
/// adapter needs disk, exactly like a Git sync): the canonical container and its live symbols in
/// `(order_rank, symbol_id)` order.
fn import_file(
    adapter: &dyn LanguageAdapter,
    path: &str,
    content: &str,
) -> Result<(Container, Vec<SymbolVersion>), String> {
    let files = BTreeMap::from([(path.to_string(), content.to_string())]);
    let imported = parse_file(adapter, &files, path)
        .map_err(|e| format!("write_file: the adapter could not import `{path}`: {e}"))?;
    let container = imported
        .containers
        .values()
        .find(|c| c.path_meta == path)
        .cloned()
        .ok_or_else(|| {
            format!(
                "write_file: no adapter imported `{path}` (an unsupported path, or content the \
                 adapter skips: empty, binary or oversized)"
            )
        })?;
    let mut symbols: Vec<SymbolVersion> = imported
        .symbols
        .into_values()
        .filter(|sv| sv.alive && sv.container_id == container.container_id)
        .collect();
    symbols.sort_by(|a, b| (a.order_rank, &a.symbol_id).cmp(&(b.order_rank, &b.symbol_id)));
    Ok((container, symbols))
}

/// The record of `sid` at `tx.base + staged` (live or tombstone), if any.
fn stored_record(
    store: &dyn ObjectStore,
    tx: &TxHandle,
    sid: &str,
) -> Result<Option<SymbolVersion>, Failure> {
    if let Some(staged) = tx.writes.get(sid) {
        return Ok(Some(staged.clone()));
    }
    store
        .get_symbol_in_snapshot(&tx.base_snapshot_id, sid)
        .map_err(|e| Failure::Refused("stage_failed", e.to_string()))
}

/// Whether `next` differs from `current` in anything but `order_rank`.
fn content_changed(current: &SymbolVersion, next: &SymbolVersion) -> bool {
    current.alive != next.alive
        || current.body != next.body
        || current.doc != next.doc
        || current.visibility != next.visibility
        || current.kind != next.kind
        || current.display_name != next.display_name
        || current.namespace != next.namespace
        || current.parent_id != next.parent_id
        || current.container_id != next.container_id
}

/// `base` carrying the imported content and position. Provenance and `sym_ver` are kept;
/// `stage_write` re-extracts refs and contract when the body changed.
fn rewrite_record(
    base: &SymbolVersion,
    imported: &SymbolVersion,
    cid: &str,
    parent_id: Option<SymbolId>,
) -> SymbolVersion {
    let mut next = base.clone();
    next.alive = true;
    next.container_id = cid.to_string();
    next.language.clone_from(&imported.language);
    next.kind.clone_from(&imported.kind);
    next.display_name.clone_from(&imported.display_name);
    next.namespace.clone_from(&imported.namespace);
    next.parent_id = parent_id;
    next.visibility.clone_from(&imported.visibility);
    next.body.clone_from(&imported.body);
    next.doc.clone_from(&imported.doc);
    next.order_rank = imported.order_rank;
    next.rehash();
    next
}

/// Imported id -> staged id: the same id when it is live in the file, else a live record of the
/// same `(namespace, name, kind)` (a file first written with explicit ids keeps them).
fn match_ids(
    existing: &BTreeMap<SymbolId, SymbolVersion>,
    symbols: &[SymbolVersion],
) -> BTreeMap<SymbolId, SymbolId> {
    let mut ids: BTreeMap<SymbolId, SymbolId> = symbols
        .iter()
        .filter(|sv| existing.contains_key(&sv.symbol_id))
        .map(|sv| (sv.symbol_id.clone(), sv.symbol_id.clone()))
        .collect();
    for sv in symbols {
        if ids.contains_key(&sv.symbol_id) {
            continue;
        }
        let reuse = existing
            .values()
            .find(|old| {
                !ids.values().any(|id| id == &old.symbol_id)
                    && old.namespace == sv.namespace
                    && old.display_name == sv.display_name
                    && old.kind == sv.kind
            })
            .map_or_else(|| sv.symbol_id.clone(), |old| old.symbol_id.clone());
        ids.insert(sv.symbol_id.clone(), reuse);
    }
    ids
}

impl McpServer {
    /// `write_file`: import `content` as `path` and stage it all-or-nothing (see the module docs).
    /// Fails closed with a `code`: `invalid_params`, `invalid_path`, `tx_not_found`,
    /// `container_exists` (+ `fix_hint`), `parse_failed`, `language_mismatch`, `symbol_exists`,
    /// `policy_denied`, `stage_limit` or `stage_failed`; on any failure the tx is unchanged.
    pub(crate) fn write_file_tool(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        params: &Value,
        detail: &mut Option<Value>,
    ) -> Result<Value, String> {
        let request = WriteFileRequest::parse(params)
            .map_err(|(code, error)| fail(detail, code, None, error))?;
        let tx_id = request.tx_id;
        let current = {
            let Some(tx) = self.commit_engine.active_tx(tx_id) else {
                return Err(fail(
                    detail,
                    "tx_not_found",
                    None,
                    format!("tx not found: {tx_id}"),
                ));
            };
            existing_container(store, tx, &request.path)
                .map_err(|error| fail(detail, "stage_failed", None, error))?
        };
        if current.is_some() && !request.overwrite {
            return Err(fail(
                detail,
                "container_exists",
                Some(EXISTS_HINT),
                format!("write_file: `{}` already exists", request.path),
            ));
        }
        let (imported, symbols) = import_file(adapter, &request.path, &request.content)
            .map_err(|error| fail(detail, "parse_failed", None, error))?;
        let checkpoint = self
            .commit_engine
            .checkpoint_tx(tx_id)
            .map_err(|error| error.to_string())?;
        let staged = self
            .plan_write_file(store, tx_id, current.as_ref(), imported, &symbols)
            .and_then(|plan| {
                self.preflight_policy(store, adapter, tx_id, &plan)?;
                self.stage_write_file(store, adapter, tx_id, plan)
            });
        let failure = match staged {
            Ok(report) => return Ok(report),
            Err(failure) => failure,
        };
        let restored = self.commit_engine.restore_tx(checkpoint);
        let (code, message) = match failure {
            Failure::Refused(code, message) => (code, message),
            Failure::Commit(error) => {
                let message = Self::policy_tool_error(detail, &error);
                (commit_error_code(&error), message)
            }
        };
        let message = match restored {
            Ok(()) => format!("write_file: {message}"),
            Err(error) => format!("write_file: {message} (the tx could not be restored: {error})"),
        };
        Err(fail(detail, code, None, message))
    }

    /// Diff the imported file against its live container (if any) into a [`Plan`].
    fn plan_write_file(
        &self,
        store: &dyn ObjectStore,
        tx_id: u64,
        current: Option<&Container>,
        imported: Container,
        symbols: &[SymbolVersion],
    ) -> Result<Plan, Failure> {
        let tx = self
            .commit_engine
            .active_tx(tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        let mut plan = Plan {
            path: imported.path_meta.clone(),
            language: imported.language.clone(),
            ..Plan::default()
        };
        let mut existing = BTreeMap::new();
        if let Some(current) = current {
            if current.language != imported.language {
                return Err(Failure::Refused(
                    "language_mismatch",
                    format!(
                        "`{}` is a {} container but its new content imports as {}",
                        current.path_meta, current.language, imported.language
                    ),
                ));
            }
            if current.external_imports != imported.external_imports {
                plan.imports = Some(imported.external_imports.clone());
            }
            plan.container_id.clone_from(&current.container_id);
            let seeds = BTreeSet::from([current.container_id.clone()]);
            existing = self
                .commit_engine
                .tx_overlay_closure(store, tx_id, &seeds)?
                .symbols
                .into_iter()
                .filter(|(_, sv)| sv.alive && sv.container_id == current.container_id)
                .collect();
        } else {
            plan.container_id.clone_from(&imported.container_id);
            plan.create_container = Some(imported);
        }
        let ids = match_ids(&existing, symbols);
        let cid = plan.container_id.clone();
        for sv in symbols {
            let sid = ids.get(&sv.symbol_id).unwrap_or(&sv.symbol_id).clone();
            let parent = sv
                .parent_id
                .as_ref()
                .map(|p| ids.get(p).unwrap_or(p).clone());
            plan.symbols.push(json!({
                "symbol_id": sid,
                "name": sv.display_name,
                "kind": sv.kind,
                "namespace": sv.namespace,
            }));
            if let Some(old) = existing.remove(&sid) {
                let next = rewrite_record(&old, sv, &cid, parent);
                let content = content_changed(&old, &next);
                let rank = old.order_rank != next.order_rank;
                if content || rank {
                    plan.rewrites.push(Rewrite {
                        next,
                        content,
                        rank,
                        revived: false,
                    });
                } else {
                    plan.unchanged.push(sid);
                }
                continue;
            }
            match stored_record(store, tx, &sid)? {
                None => {
                    let mut fresh = sv.clone();
                    fresh.symbol_id = sid;
                    fresh.container_id.clone_from(&cid);
                    fresh.parent_id = parent;
                    fresh.alive = true;
                    fresh.rehash();
                    plan.creates.push(fresh);
                }
                Some(old) if !old.alive => plan.rewrites.push(Rewrite {
                    next: rewrite_record(&old, sv, &cid, parent),
                    content: true,
                    rank: true,
                    revived: true,
                }),
                Some(old) => {
                    return Err(Failure::Refused(
                        "symbol_exists",
                        format!(
                            "`{sid}` is already a live symbol of container `{}`",
                            old.container_id
                        ),
                    ));
                }
            }
        }
        plan.deletes = existing.into_values().map(|old| old.deleted()).collect();
        Ok(plan)
    }

    /// Fail fast (#279): check the repository policy against the WHOLE planned write set before
    /// any staging step (each of which loads a closure slice, re-analyses and re-checks policy).
    ///
    /// The probe is the open tx plus every planned record exactly as it will be staged (paths,
    /// kinds, bodies, container import lines, and so the adapter's `module_requests`) except
    /// `refs`, which staging re-extracts and the probe therefore leaves EMPTY. No rule denies
    /// because a reference is missing, so a denial here is one staging would reach too; a
    /// violation only a re-extracted reference reveals still fails closed when it is staged. A
    /// non-policy error is left to staging, which reports it with its usual code.
    fn preflight_policy(
        &self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: u64,
        plan: &Plan,
    ) -> Result<(), Failure> {
        let tx = self
            .commit_engine
            .active_tx(tx_id)
            .ok_or(CommitError::TxNotFound(tx_id))?;
        let mut probe = tx.clone();
        if let Some(container) = &plan.create_container {
            probe
                .container_writes
                .insert(container.container_id.clone(), container.clone());
        }
        if let Some(imports) = &plan.imports
            && let Some(mut container) = existing_container(store, tx, &plan.path)
                .map_err(|error| Failure::Refused("stage_failed", error))?
        {
            container.external_imports.clone_from(imports);
            probe
                .container_writes
                .insert(container.container_id.clone(), container);
        }
        let records = plan
            .deletes
            .iter()
            .chain(plan.rewrites.iter().map(|rewrite| &rewrite.next))
            .chain(&plan.creates);
        for record in records {
            let mut record = record.clone();
            record.refs.clear();
            probe.writes.insert(record.symbol_id.clone(), record);
        }
        probe.order_touched.insert(plan.container_id.clone());
        match CommitEngine::check_commit_policy_with_adapter(
            store,
            &probe,
            &tx.base_snapshot_id,
            &BTreeMap::new(),
            &self.repo_policy,
            self.commit_engine.caller_policy_scope(),
            self.commit_engine.test_classifier(),
            Some(adapter),
        ) {
            Err(denied @ CommitError::PolicyDenied(_)) => Err(Failure::Commit(denied)),
            Ok(()) | Err(_) => Ok(()),
        }
    }

    /// Stage a [`Plan`] (container or its imports, deletes, rewrites, creates) without per-step
    /// checker runs, then validate the staged file once.
    fn stage_write_file(
        &mut self,
        store: &dyn ObjectStore,
        adapter: &dyn LanguageAdapter,
        tx_id: u64,
        plan: Plan,
    ) -> Result<Value, Failure> {
        let ids = |list: &[SymbolVersion]| -> Vec<SymbolId> {
            list.iter().map(|sv| sv.symbol_id.clone()).collect()
        };
        let rewritten = |pick: fn(&Rewrite) -> bool| -> Vec<SymbolId> {
            plan.rewrites
                .iter()
                .filter(|r| pick(r))
                .map(|r| r.next.symbol_id.clone())
                .collect()
        };
        let mut created = ids(&plan.creates);
        created.extend(rewritten(|r| r.revived));
        let updated = rewritten(|r| r.content && !r.revived);
        let reordered = rewritten(|r| !r.content);
        let deleted = ids(&plan.deletes);
        let overwritten = plan.create_container.is_none();
        // Content that re-imports to the live file stages nothing: report a no-op, never
        // `staged: true` followed by an empty commit (#260).
        let changed = !overwritten
            || plan.imports.is_some()
            || !plan.deletes.is_empty()
            || !plan.rewrites.is_empty()
            || !plan.creates.is_empty();
        let imports_updated = plan.imports.is_some();
        let cid = plan.container_id.clone();
        let touched = BTreeSet::from([cid.clone()]);

        // Every step stages through `DeferValidation`: it is re-analysed and admitted by the full
        // repository policy exactly as before, but the per-step advisory check (a compiler run per
        // rank-shifted symbol) is skipped; `validate_staged` checks the finished file once below
        // (#279). So a policy denial fails the call before ANY checker run.
        let staging = DeferValidation(adapter);
        if let Some(container) = plan.create_container {
            self.commit_engine
                .stage_create_container(store, tx_id, container)?;
        }
        if let Some(imports) = plan.imports {
            self.commit_engine.stage_update_container_imports(
                store,
                &staging,
                tx_id,
                cid.clone(),
                imports,
            )?;
        }
        for tombstone in plan.deletes {
            self.commit_engine
                .stage_write(store, &staging, tx_id, tombstone, touched.clone())?;
        }
        // Rewrites (re-ranks included) precede creates: a create is analysed against its
        // module projected at the file's final order, and a rewrite can free a scope key.
        for rewrite in plan.rewrites {
            let order = if rewrite.rank {
                touched.clone()
            } else {
                BTreeSet::new()
            };
            self.commit_engine
                .stage_write(store, &staging, tx_id, rewrite.next, order)?;
        }
        for fresh in plan.creates {
            self.commit_engine
                .stage_create_symbol(store, &staging, tx_id, fresh, None)?;
        }
        let diagnostics = self.commit_engine.validate_staged(store, adapter, tx_id)?;
        Ok(json!({
            "ok": true,
            "staged": changed,
            "no_op": !changed,
            "path": plan.path,
            "container_id": cid,
            "language": plan.language,
            "overwritten": overwritten,
            "imports_updated": imports_updated,
            "created_symbols": created,
            "updated_symbols": updated,
            "reordered_symbols": reordered,
            "deleted_symbols": deleted,
            "unchanged_symbols": plan.unchanged,
            "symbols": plan.symbols,
            "advisory_diagnostics": diagnostics,
        }))
    }
}

/// `write_file` schema for `tools/list`.
pub(crate) fn write_file_tool_schema() -> Value {
    json!({
        "name": "write_file",
        "description": "Stage a whole file, adapter-imported, all-or-nothing. Existing path: container_exists unless overwrite (stages only changed symbols)",
        "inputSchema": {
            "type": "object",
            "required": ["tx_id", "path", "content"],
            "properties": {
                "tx_id": { "type": "integer" },
                "path": { "type": "string" },
                "content": { "type": "string" },
                "overwrite": { "type": "boolean" }
            }
        }
    })
}
