//! The legacy stdio sidecar front end (`adapters/rs`, `sace-adapter-rs` binary).
//!
//! One JSON request per stdin line → one JSON response per stdout line, the protocol of
//! `crates/sace-adapter-stdio`. Nothing else is ever written to stdout (cargo output is
//! captured; logs go to stderr). Every method is served by the same [`RustAdapter`] the
//! in-process `rust=builtin` route uses.

use crate::model::{Contract, Snapshot, SymbolVersion};
use crate::{LANGUAGE, RustAdapter, check, extract, lifecycle, release_spans};
use sace_engine::{ContainerMoveRequest, LanguageAdapter};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Write};
use std::path::PathBuf;

fn decode<T: serde::de::DeserializeOwned>(params: &Value, key: &str) -> Result<T, String> {
    serde_json::from_value(params.get(key).cloned().unwrap_or(Value::Null))
        .map_err(|e| format!("invalid `{key}` param: {e}"))
}

fn str_param(params: &Value, key: &str) -> String {
    params
        .get(key)
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_string()
}

fn to_value<T: serde::Serialize>(value: &T) -> Result<Value, String> {
    serde_json::to_value(value).map_err(|e| format!("cannot encode the reply: {e}"))
}

/// Accept a partial `symbol` object (e.g. just `body` + `container_id` for a new symbol), filling
/// every missing `SymbolVersion` field from the body itself.
fn partial_symbol(v: &Value) -> Result<SymbolVersion, String> {
    let obj = v.as_object().ok_or("`symbol` must be an object")?;
    let body = obj.get("body").and_then(Value::as_str).unwrap_or_default();
    let (info, surface, doc) = if obj.get("parent_id").and_then(Value::as_str).is_some() {
        crate::associated_metadata(body)
    } else {
        let info = extract::parse_single_item(body)
            .ok()
            .and_then(|it| extract::item_info(&it, 0));
        (info, extract::surface_for(body), extract::doc_for(body))
    };
    let mut full = json!({
        "symbol_id": "__new_symbol__",
        "alive": true,
        "language": LANGUAGE,
        "kind": info.as_ref().map_or("item", |i| i.kind),
        "display_name": info.as_ref().map(|i| i.name.clone()).unwrap_or_default(),
        "namespace": info.as_ref().map_or("item", |i| i.namespace),
        "container_id": "",
        "parent_id": null,
        "visibility": info.as_ref().map_or_else(|| "private".into(), |i| i.visibility.clone()),
        "body": body,
        "doc": doc,
        "contract": Contract::new(LANGUAGE, surface),
        "refs": [],
        "order_rank": 0,
        "body_hash": "",
        "version_hash": "",
        "body_commit": "",
        "meta_commit": "",
        "last_commit": "",
        "sym_ver": 0,
    });
    for (k, val) in obj {
        full[k] = val.clone();
    }
    let mut sv: SymbolVersion =
        serde_json::from_value(full).map_err(|e| format!("invalid `symbol`: {e}"))?;
    sv.rehash();
    Ok(sv)
}

fn resolve_and_extract(adapter: &RustAdapter, params: &Value) -> Result<Value, String> {
    let mut snap: Snapshot = decode(params, "snapshot")?;
    let symbol: SymbolVersion = match params.get("symbol") {
        Some(v) if !v.is_null() => partial_symbol(v)?,
        _ => {
            let sid = str_param(params, "symbol_id");
            snap.symbols
                .get(&sid)
                .cloned()
                .ok_or_else(|| format!("symbol not found: {sid}"))?
        }
    };
    if !symbol.alive {
        return Ok(json!({
            "refs": [],
            "unresolved": [],
            "candidates": {},
            "contract": symbol.contract,
        }));
    }
    snap.symbols
        .insert(symbol.symbol_id.clone(), symbol.clone());
    let analyzed = adapter.analyze(&snap, &symbol);
    let mut candidates: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for name in &analyzed.unresolved {
        let hits: Vec<String> = snap
            .symbols
            .values()
            .filter(|s| {
                s.alive
                    && s.parent_id.is_none()
                    && crate::resolve::base_name(&s.display_name) == name
                    && s.symbol_id != symbol.symbol_id
            })
            .map(|s| s.symbol_id.clone())
            .collect();
        if !hits.is_empty() {
            candidates.insert(name.clone(), hits);
        }
    }
    let unresolved: Vec<&String> = analyzed
        .unresolved
        .iter()
        .filter(|n| candidates.contains_key(*n))
        .collect();
    Ok(json!({
        "refs": analyzed.refs,
        "unresolved": unresolved,
        "candidates": candidates,
        "contract": analyzed.contract,
        "doc": analyzed.doc,
    }))
}

pub(crate) fn handle(adapter: &RustAdapter, method: &str, params: &Value) -> Result<Value, String> {
    match method {
        "import_repo" => to_value(&adapter.import_repo(&str_param(params, "repo_root"))?),
        "import_files" => {
            let files: Vec<String> = decode(params, "files")?;
            to_value(&adapter.import_files(&str_param(params, "repo_root"), &files)?)
        }
        // #279: one file parsed in memory (no scratch checkout, no workspace scan); the result
        // is what `import_files` yields for a checkout holding only that file.
        "parse_in_memory" => to_value(&crate::import::parse_in_memory(
            &str_param(params, "path"),
            &str_param(params, "content"),
        )),
        "project_container" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            to_value(&crate::project::project_container(
                &snap,
                &str_param(params, "container_id"),
            )?)
        }
        "validation_auxiliary_files" => Ok(json!(crate::AUXILIARY_FILES)),
        "validation_referenced_paths" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            let root = check::pick_root(&adapter.roots(), &snap);
            Ok(json!({ "paths": crate::includes::referenced_paths(&snap, root.as_deref()) }))
        }
        "validate_scoped" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            let to_check: BTreeSet<String> = decode(params, "to_check")?;
            let engine = check::Engine::select(params.get("engine").and_then(Value::as_str))?;
            let flag = |name: &str| params.get(name).and_then(Value::as_bool).unwrap_or(false);
            Ok(adapter
                .validate(
                    &snap,
                    &to_check,
                    engine,
                    check::ValidateHints {
                        direct_packages_only: flag("direct_packages_only"),
                        advisory: flag("advisory"),
                    },
                )
                .to_json())
        }
        "impacted" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            Ok(json!({ "impacted": crate::resolve::impacted(&snap, &str_param(params, "target")) }))
        }
        // Rust items have no inferred cross-item contracts that change another symbol's face.
        "compute_derived_writes" => Ok(json!({ "derived_writes": {} })),
        "classify_compat" => {
            let old: Contract = decode(params, "old")?;
            let new: Contract = decode(params, "new")?;
            Ok(json!({ "compat": crate::classify_compat(&old, &new) }))
        }
        "parse_symbol" => to_value(&crate::parse_symbol(&str_param(params, "body"))),
        "extract_contract" => Ok(json!({
            "contract": Contract::new(LANGUAGE, extract::surface_for(&str_param(params, "body")))
        })),
        "analyze_symbol" | "resolve_and_extract" => resolve_and_extract(adapter, params),
        "plan_move_containers" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            let moves = decode::<Vec<ContainerMoveRequest>>(params, "moves")?;
            to_value(&adapter.plan_move_containers(&snap, &moves)?)
        }
        "rename_symbol_body" => {
            let (body, replacements) = adapter.rename_symbol_body(
                LANGUAGE,
                &str_param(params, "body"),
                &str_param(params, "old_name"),
                &str_param(params, "new_name"),
                params
                    .get("is_definition")
                    .and_then(Value::as_bool)
                    .unwrap_or(false),
            )?;
            Ok(json!({ "body": body, "replacements": replacements }))
        }
        // Test hook (only with `SACE_RS_TEST_HOOKS=1`): a long request, optionally running in a
        // child process, for the lifecycle tests.
        "__sleep_ms" if std::env::var_os("SACE_RS_TEST_HOOKS").is_some_and(|v| v == "1") => {
            let ms = params.get("ms").and_then(Value::as_u64).unwrap_or(0);
            if params
                .get("child")
                .and_then(Value::as_bool)
                .unwrap_or(false)
            {
                let secs = format!("{}.{:03}", ms / 1000, ms % 1000);
                let status = sace_host::command("sleep")
                    .arg(secs)
                    .stdin(std::process::Stdio::null())
                    .status()
                    .map_err(|e| format!("sleep: {e}"))?;
                return Ok(json!({ "slept_ms": ms, "child_ok": status.success() }));
            }
            std::thread::sleep(std::time::Duration::from_millis(ms));
            Ok(json!({ "slept_ms": ms }))
        }
        other => Err(format!("unknown method: {other}")),
    }
}

/// The text of a caught panic payload.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()))
        .unwrap_or_default()
}

/// Answer one request line.
fn reply(adapter: &RustAdapter, line: &str) -> Value {
    let req = match serde_json::from_str::<Value>(line) {
        Err(e) => return json!({ "id": 0, "ok": false, "error": format!("invalid request: {e}") }),
        Ok(req) => req,
    };
    let id = req.get("id").cloned().unwrap_or(json!(0));
    let method = req
        .get("method")
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_string();
    let params = req.get("params").cloned().unwrap_or(json!({}));
    lifecycle::set_busy(true);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        handle(adapter, &method, &params)
    }))
    .unwrap_or_else(|p| {
        Err(format!(
            "adapter panic in `{method}`: {}",
            panic_message(p.as_ref())
        ))
    });
    // Spans live in a thread-local source map that grows with every parse.
    release_spans();
    match result {
        Ok(r) => json!({ "id": id, "ok": true, "result": r }),
        Err(e) => json!({ "id": id, "ok": false, "error": e }),
    }
}

/// Run the stdio sidecar until stdin closes (the `sace-adapter-rs` binary's `main`). Also
/// serves as the `RUSTC_WRAPPER` when Cargo starts this executable for flag capture.
pub fn stdio_main() {
    if let Some(code) = crate::rustc_wrapper_entry() {
        std::process::exit(code);
    }
    let repo_root = std::env::var_os("SACE_REPO_ROOT").map(PathBuf::from);
    let adapter = RustAdapter::new(repo_root.as_deref(), None, None);
    // The worker stays on the main thread (deep `syn` recursion needs its stack, and span
    // invalidation is thread-local). A reader thread keeps draining stdin while a long request
    // runs, and the watchdog exits the moment the parent dies (see `lifecycle`).
    let (tx, rx) = std::sync::mpsc::channel::<String>();
    let reader = std::thread::Builder::new()
        .name("sace-stdin-reader".into())
        .spawn(move || {
            for line in std::io::stdin().lock().lines() {
                let Ok(line) = line else { break };
                if tx.send(line).is_err() {
                    break;
                }
            }
            // EOF / read error: dropping `tx` ends the worker loop once queued requests are done.
            lifecycle::note_stdin_closed();
        });
    if let Err(e) = reader {
        eprintln!("[sace-adapter-rs] cannot start the stdin reader: {e}");
        return;
    }
    lifecycle::start_watchdog();
    for line in rx {
        if line.trim().is_empty() {
            continue;
        }
        let resp = reply(&adapter, &line);
        // Locked per reply (the watchdog probes stdout under the same lock), busy cleared first.
        let mut stdout = std::io::stdout().lock();
        lifecycle::set_busy(false);
        let written = writeln!(stdout, "{resp}").and_then(|()| stdout.flush());
        drop(stdout);
        if written.is_err() {
            lifecycle::abandon("stdout is closed; nobody can read a reply");
        }
    }
}
