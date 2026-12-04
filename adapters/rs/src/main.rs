//! `sace-adapter-rs`: SACE `LanguageAdapter` stdio sidecar for Rust.
//!
//! One JSON request per stdin line → one JSON response per stdout line, same protocol as
//! `adapters/ts/src/protocol.ts` and `crates/sace-core/src/stdio_adapter.rs`. Nothing else is
//! ever written to stdout (cargo output is captured; logs go to stderr).

mod bridges;
mod check;
mod extract;
mod import;
mod lifecycle;
mod model;
mod project;
mod ra_daemon;
mod rename;
mod resolve;
mod rustc_direct;

use check::CheckState;
use extract::{item_info, parse_single_item, surface_for};
use model::{Contract, Snapshot, SymbolVersion};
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

fn parse_symbol(body: &str) -> Value {
    match parse_single_item(body) {
        Err((line, message)) => {
            json!({ "ok": false, "syntax_error": { "line": line, "message": message } })
        }
        Ok(item) => {
            let info = item_info(&item, 0);
            json!({
                "ok": true,
                "kind": info.as_ref().map(|i| i.kind),
                "namespace": info.as_ref().map(|i| i.namespace),
                "display_name": info.as_ref().map(|i| i.name.clone()),
                "visibility": info.as_ref().map(|i| i.visibility.clone()),
                "contract": Contract::new(import::LANGUAGE, &surface_for(body)),
                "doc": extract::doc_for(body),
            })
        }
    }
}

/// Compatibility of two contract surfaces. Rust has very few non-breaking face changes: we
/// recognise new members added to an inherent `impl` block; any other change is `Breaking`.
fn classify_compat(old: &Contract, new: &Contract) -> &'static str {
    if old.surface == new.surface {
        return "Identical";
    }
    if old.language != new.language {
        return "Unknown";
    }
    // Boundary lines (`provides` / `consumes`, see `bridges`) never change the Rust face: the
    // engine relinks cross-language edges from them on its own.
    let (old_native, new_native) = (
        bridges::strip_lines(&old.surface),
        bridges::strip_lines(&new.surface),
    );
    if old_native == new_native {
        return "Compatible";
    }
    let (old, new) = (
        &Contract::new(&old.language, &old_native),
        &Contract::new(&new.language, &new_native),
    );
    let header = |s: &str| s.split_once('{').map(|(h, _)| h.trim().to_string());
    let inherent_impl =
        |h: &str| (h.starts_with("impl") || h.contains(" impl")) && !h.contains(" for ");
    if let (Some(ha), Some(hb)) = (header(&old.surface), header(&new.surface))
        && ha == hb
        && inherent_impl(&ha)
        && impl_members(&old.surface).is_subset(&impl_members(&new.surface))
    {
        return "Compatible";
    }
    "Breaking"
}

fn impl_members(surface: &str) -> BTreeSet<String> {
    let inner = surface.split_once('{').map(|(_, r)| r).unwrap_or("");
    let inner = inner.rsplit_once('}').map(|(l, _)| l).unwrap_or(inner);
    inner
        .split(';')
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect()
}

fn associated_metadata(body: &str) -> (Option<extract::ItemInfo>, String, String) {
    let Ok(item) = extract::parse_impl_member(body) else {
        return (None, extract::collapse(body), String::new());
    };
    let Some((info, attrs)) = extract::impl_member_info(&item) else {
        return (None, extract::collapse(body), String::new());
    };
    (
        Some(info),
        extract::impl_member_surface(body, &item),
        extract::doc_of(attrs),
    )
}

/// Accept a partial `symbol` object (e.g. just `body` + `container_id` for a new symbol), filling
/// every missing `SymbolVersion` field from the body itself.
fn partial_symbol(v: &Value) -> Result<SymbolVersion, String> {
    let obj = v.as_object().ok_or("`symbol` must be an object")?;
    let body = obj.get("body").and_then(Value::as_str).unwrap_or_default();
    let (info, surface, doc) = if obj.get("parent_id").and_then(Value::as_str).is_some() {
        associated_metadata(body)
    } else {
        let info = parse_single_item(body)
            .ok()
            .and_then(|it| item_info(&it, 0));
        (info, surface_for(body), extract::doc_for(body))
    };
    let mut full = json!({
        "symbol_id": "__new_symbol__",
        "alive": true,
        "language": import::LANGUAGE,
        "kind": info.as_ref().map(|i| i.kind).unwrap_or("item"),
        "display_name": info.as_ref().map(|i| i.name.clone()).unwrap_or_default(),
        "namespace": info.as_ref().map(|i| i.namespace).unwrap_or("item"),
        "container_id": "",
        "parent_id": null,
        "visibility": info.as_ref().map(|i| i.visibility.clone()).unwrap_or_else(|| "private".into()),
        "body": body,
        "doc": doc,
        "contract": Contract::new(import::LANGUAGE, &surface),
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

fn resolve_and_extract(state: &mut CheckState, params: &Value) -> Result<Value, String> {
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
    let root = check::pick_root(state, &snap);
    let idx = resolve::CrateIndex::build_cached(&snap, root.as_deref(), state);
    let (refs, unresolved) = idx.refs_for(&symbol);
    let mut candidates: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for name in &unresolved {
        let hits: Vec<String> = snap
            .symbols
            .values()
            .filter(|s| {
                s.alive
                    && s.parent_id.is_none()
                    && resolve::base_name(&s.display_name) == name
                    && s.symbol_id != symbol.symbol_id
            })
            .map(|s| s.symbol_id.clone())
            .collect();
        if !hits.is_empty() {
            candidates.insert(name.clone(), hits);
        }
    }
    let unresolved: Vec<&String> = unresolved
        .iter()
        .filter(|n| candidates.contains_key(*n))
        .collect();
    let (surface, doc) = if symbol.parent_id.is_some() {
        let (_, surface, doc) = associated_metadata(&symbol.body);
        (surface, doc)
    } else {
        (surface_for(&symbol.body), extract::doc_for(&symbol.body))
    };
    Ok(json!({
        "refs": refs,
        "unresolved": unresolved,
        "candidates": candidates,
        "contract": Contract::new(import::LANGUAGE, &surface),
        "doc": doc,
    }))
}

fn handle(state: &mut CheckState, method: &str, params: &Value) -> Result<Value, String> {
    match method {
        "import_repo" => {
            let root = PathBuf::from(str_param(params, "repo_root"));
            let snap = import::import_repo_cached(&root, state)?;
            state.note_root(&root);
            Ok(serde_json::to_value(snap).unwrap())
        }
        "import_files" => {
            let root = PathBuf::from(str_param(params, "repo_root"));
            let files: Vec<String> = decode(params, "files")?;
            let snap = import::import_files_cached(&root, &files, state)?;
            state.note_root(&root);
            Ok(serde_json::to_value(snap).unwrap())
        }
        // #279: one file parsed in memory (no scratch checkout, no workspace scan); the result
        // is what `import_files` yields for a checkout holding only that file.
        "parse_in_memory" => {
            let snap =
                import::parse_in_memory(&str_param(params, "path"), &str_param(params, "content"));
            Ok(serde_json::to_value(snap).unwrap())
        }
        "project_container" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            let proj = project::project_container(&snap, &str_param(params, "container_id"))?;
            Ok(serde_json::to_value(proj).unwrap())
        }
        "validation_auxiliary_files" => Ok(json!([
            "Cargo.toml",
            "Cargo.lock",
            "rust-toolchain",
            "rust-toolchain.toml",
            ".cargo/config",
            ".cargo/config.toml",
        ])),
        "validation_referenced_paths" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            let root = check::pick_root(state, &snap);
            Ok(json!({ "paths": includes::referenced_paths(&snap, root.as_deref()) }))
        }
        "validate_scoped" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            let to_check: BTreeSet<String> = decode(params, "to_check")?;
            let engine = check::Engine::select(params.get("engine").and_then(Value::as_str))?;
            Ok(check::validate_scoped(state, &snap, &to_check, engine).to_json())
        }
        "impacted" => {
            let snap: Snapshot = decode(params, "snapshot")?;
            Ok(json!({ "impacted": resolve::impacted(&snap, &str_param(params, "target")) }))
        }
        // Rust items have no inferred cross-item contracts that change another symbol's face.
        "compute_derived_writes" => Ok(json!({ "derived_writes": {} })),
        "classify_compat" => {
            let old: Contract = decode(params, "old")?;
            let new: Contract = decode(params, "new")?;
            Ok(json!({ "compat": classify_compat(&old, &new) }))
        }
        "parse_symbol" => Ok(parse_symbol(&str_param(params, "body"))),
        "extract_contract" => Ok(json!({
            "contract": Contract::new(import::LANGUAGE, &surface_for(&str_param(params, "body")))
        })),
        "analyze_symbol" | "resolve_and_extract" => resolve_and_extract(state, params),
        "rename_symbol_body" => {
            let body = str_param(params, "body");
            let r = rename::rename_symbol_body(
                &body,
                &str_param(params, "old_name"),
                &str_param(params, "new_name"),
                params
                    .get("is_definition")
                    .and_then(Value::as_bool)
                    .unwrap_or(false),
            )?;
            let cwd = state.roots.last().map(PathBuf::as_path);
            let formatted = rename::format_renamed(&body, &r.body, cwd);
            Ok(json!({ "body": formatted, "replacements": r.replacements }))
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
                let secs = format!("{:.3}", ms as f64 / 1000.0);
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

fn main() {
    // `RUSTC_WRAPPER` mode for direct-rustc flag capture: `sace-adapter-rs <rustc> <args...>`.
    if let Some(dir) = std::env::var_os(rustc_direct::CAPTURE_ENV) {
        let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
        if args.len() >= 2 {
            std::process::exit(rustc_direct::wrapper_main(
                std::path::Path::new(&dir),
                &args,
            ));
        }
    }
    let mut state = CheckState::default();
    if let Ok(root) = std::env::var("SACE_REPO_ROOT") {
        state.note_root(&PathBuf::from(root));
    }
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
        let resp = match serde_json::from_str::<Value>(&line) {
            Err(e) => json!({ "id": 0, "ok": false, "error": format!("invalid request: {e}") }),
            Ok(req) => {
                let id = req.get("id").cloned().unwrap_or(json!(0));
                let method = req
                    .get("method")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_string();
                let params = req.get("params").cloned().unwrap_or(json!({}));
                lifecycle::set_busy(true);
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    handle(&mut state, &method, &params)
                }))
                .unwrap_or_else(|p| {
                    let msg = p
                        .downcast_ref::<String>()
                        .cloned()
                        .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()));
                    Err(format!(
                        "adapter panic in `{method}`: {}",
                        msg.unwrap_or_default()
                    ))
                });
                // Spans live in a thread-local source map that grows with every parse.
                proc_macro2::extra::invalidate_current_thread_spans();
                match result {
                    Ok(r) => json!({ "id": id, "ok": true, "result": r }),
                    Err(e) => json!({ "id": id, "ok": false, "error": e }),
                }
            }
        };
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

mod includes;
