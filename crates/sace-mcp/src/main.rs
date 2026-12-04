//! Usable local SACE MCP stdio server binary.
//!
//! ```text
//! Usage (single language, unchanged):
//!   sace-mcp --db ./repo.sace.db --adapter-cmd node --adapter-arg adapters/ts/dist/index.js \
//!            [--import ./path/to/repo] [--cache-cap 32] [--language typescript]
//!
//! Usage (polyglot: one server + one DB for every language, cross-language contracts on):
//!   sace-mcp --db ./repo.sace.db --import ./repo \
//!            --adapter typescript=node,adapters/ts/dist/index.js \
//!            --adapter rust=adapters/rs/target/debug/sace-adapter-rs \
//!            --adapter 'python=["python3","-B","adapters/py/sace_adapter_py.py"]' \
//!            --adapter markdown=builtin \
//!            --adapter text=builtin:+.lean,.qnt,flake.nix
//! ```
//!
//! `markdown=builtin` is the in-process pure-Rust Markdown / Cursor rules adapter
//! (`sace-adapter-md`, zero external runtime). It wraps the other routes in a
//! `MarkdownOverlay`, so docs see the full polyglot snapshot (doc -> code edges, `callers`).
//! Link ratchet: `$SACE_MD_LINK_RATCHET` = `baseline-delta` (default) | `touched-section` | `strict`.
//!
//! `text=builtin` (`$SACE_TEXT_EXTENSIONS`, else the default patterns) / `text=builtin:<pattern>,...`
//! is the in-process lossless passthrough (`sace-adapter-text`), registered as the router's
//! FALLBACK: it only gets files it selects that no configured specific adapter (`rust`, `config`,
//! `markdown`, ...) owns. Without it, files and symbols of unconfigured languages fail closed.

use sace_adapter_md::{MarkdownAdapter, MarkdownOverlay};
use sace_adapter_stdio::StdioAdapter;
use sace_adapter_text::TextAdapter;
use sace_engine::{LanguageAdapter, ObjectStore, RouterAdapter, SoundnessMode};
use sace_mcp::McpServer;
use sace_mcp::adapter_catalog::{self as catalog, Wiring};
use sace_store_sqlite::SqliteStore;
use serde_json::Value;
use std::env;
use std::io::{self, BufRead, Write};
use std::process::ExitCode;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("[sace-mcp] fatal: {e}");
            ExitCode::FAILURE
        }
    }
}

/// One `--adapter <lang>=<cmd>[,<arg>...]` (or `<lang>=["cmd","arg",...]`) route.
#[derive(Debug)]
struct AdapterSpec {
    language: String,
    program: String,
    args: Vec<String>,
}

fn parse_adapter_spec(raw: &str) -> Result<AdapterSpec, String> {
    let (language, cmd) = raw
        .split_once('=')
        .ok_or_else(|| format!("--adapter `{raw}`: expected <lang>=<cmd>[,<arg>...]"))?;
    let language = language.trim().to_string();
    if language.is_empty() {
        return Err(format!("--adapter `{raw}`: empty language name"));
    }
    let cmd = cmd.trim();
    let mut parts: Vec<String> = if cmd.starts_with('[') {
        serde_json::from_str(cmd)
            .map_err(|e| format!("--adapter `{raw}`: invalid JSON argv array: {e}"))?
    } else {
        cmd.split(',').map(ToString::to_string).collect()
    };
    if parts.is_empty() || parts[0].trim().is_empty() {
        return Err(format!("--adapter `{raw}`: empty command"));
    }
    let program = parts.remove(0);
    Ok(AdapterSpec {
        language,
        program,
        args: parts,
    })
}

/// `--adapter <lang>=builtin`: an in-process pure-Rust adapter.
const BUILTIN: &str = catalog::BUILTIN_COMMAND;

/// `text=builtin` or `text=builtin:<pattern>[,<pattern>...]` (the text fallback route).
fn is_text_builtin(spec: &AdapterSpec) -> bool {
    matches!(
        catalog::spec(&spec.language).and_then(|s| s.builtin),
        Some(Wiring::TextFallback)
    ) && (spec.program == BUILTIN || spec.program.starts_with("builtin:"))
}

fn is_builtin(spec: &AdapterSpec) -> bool {
    (spec.program == BUILTIN && spec.args.is_empty()) || is_text_builtin(spec)
}

/// Register every in-process built-in of `specs` on `router` (sidecars are spawned by the
/// caller) and reject unsupported built-in specs before anything is spawned. `text=builtin`
/// becomes the router's fallback (specific routes keep their files whatever the flag order);
/// `markdown=builtin` reserves `markdown` for the overlay. Returns whether `markdown=builtin`
/// was given.
fn register_builtins(router: &mut RouterAdapter, specs: &[AdapterSpec]) -> Result<bool, String> {
    let mut markdown = false;
    for spec in specs {
        if is_text_builtin(spec) {
            let text = TextAdapter::from_builtin_command(&spec.program, &spec.args)
                .unwrap_or_else(|| Err("not a built-in text route".into()))
                .map_err(|e| format!("--adapter {}={}: {e}", spec.language, spec.program))?;
            router.register_fallback(spec.language.clone(), Box::new(text));
            router.set_import_path_discovery(&spec.language, sace_mcp::text_import_candidates);
            continue;
        }
        if spec.program.starts_with("builtin:") {
            return Err(format!(
                "--adapter {}={}: only `{}=builtin` takes a pattern list",
                spec.language,
                spec.program,
                sace_adapter_text::LANGUAGE
            ));
        }
        if !is_builtin(spec) {
            continue;
        }
        let child = match catalog::builtin_wiring(&spec.language) {
            Some(Wiring::MarkdownOverlay) => {
                markdown = true;
                continue;
            }
            Some(Wiring::Router(build)) => build(),
            Some(Wiring::TypeScript | Wiring::Python | Wiring::Rust | Wiring::Sfc) => {
                return Err(format!(
                    "--adapter {}=builtin: this built-in adapter is served by `sace-server`; \
                     run it as a sidecar here (supported built-ins: {})",
                    spec.language,
                    mcp_builtin_languages()
                ));
            }
            Some(Wiring::TextFallback) | None => {
                return Err(format!(
                    "--adapter {}=builtin: unsupported built-in adapter (supported: {})",
                    spec.language,
                    mcp_builtin_languages()
                ));
            }
        };
        router.register(spec.language.clone(), child);
        router.set_import_path_discovery(&spec.language, sace_mcp::git_import_candidates);
    }
    if markdown {
        router.reserve_language("markdown");
    }
    Ok(markdown)
}

/// The catalog built-ins this binary constructs itself (the `Router` ones, the Markdown
/// overlay and the text fallback; TypeScript / Python / Rust / SFC need `sace-server`).
fn mcp_builtin_languages() -> String {
    catalog::CATALOG
        .iter()
        .filter(|spec| {
            matches!(
                spec.builtin,
                Some(Wiring::Router(_) | Wiring::MarkdownOverlay | Wiring::TextFallback)
            )
        })
        .map(|spec| spec.language)
        .collect::<Vec<_>>()
        .join(", ")
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().collect();
    let mut db_path = "sace.db".to_string();
    let mut adapter_cmd = "node".to_string();
    let mut adapter_args: Vec<String> = Vec::new();
    let mut import_dir: Option<String> = None;
    let mut repo_root: Option<String> = None;
    let mut cache_cap: usize = 32;
    let mut language = "typescript".to_string();
    let mut specs: Vec<AdapterSpec> = Vec::new();
    let mut default_text_fallback = true;
    let mut agent_id: Option<String> = None;
    let mut session_id: Option<String> = None;
    let mut tx_warn_threshold = sace_mcp::stage_batch::DEFAULT_TX_WARN_THRESHOLD;
    let mut tool_profile_arg: Option<String> = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--db" if i + 1 < args.len() => {
                db_path.clone_from(&args[i + 1]);
                i += 2;
            }
            "--adapter-cmd" if i + 1 < args.len() => {
                adapter_cmd.clone_from(&args[i + 1]);
                i += 2;
            }
            "--adapter-arg" if i + 1 < args.len() => {
                adapter_args.push(args[i + 1].clone());
                i += 2;
            }
            "--import" if i + 1 < args.len() => {
                import_dir = Some(args[i + 1].clone());
                i += 2;
            }
            "--repo-root" if i + 1 < args.len() => {
                repo_root = Some(args[i + 1].clone());
                i += 2;
            }
            "--cache-cap" if i + 1 < args.len() => {
                cache_cap = args[i + 1].parse().unwrap_or(32);
                i += 2;
            }
            "--adapter" if i + 1 < args.len() => {
                specs.push(parse_adapter_spec(&args[i + 1])?);
                i += 2;
            }
            "--no-default-text" => {
                default_text_fallback = false;
                i += 1;
            }
            "--agent-id" if i + 1 < args.len() => {
                agent_id = Some(args[i + 1].clone());
                i += 2;
            }
            "--session-id" if i + 1 < args.len() => {
                session_id = Some(args[i + 1].clone());
                i += 2;
            }
            "--tx-warn-threshold" if i + 1 < args.len() => {
                tx_warn_threshold = args[i + 1].parse().map_err(|_| {
                    format!(
                        "--tx-warn-threshold expects a non-negative integer, got `{}`",
                        args[i + 1]
                    )
                })?;
                i += 2;
            }
            "--tool-profile" if i + 1 < args.len() => {
                tool_profile_arg = Some(args[i + 1].clone());
                i += 2;
            }
            "--language" if i + 1 < args.len() => {
                language.clone_from(&args[i + 1]);
                i += 2;
            }
            "--help" | "-h" => {
                eprintln!(
                    "sace-mcp — Language-Agnostic Symbol-Addressed Code Engine MCP Server\n\n\
                     Options:\n  \
                     --db <path>            SQLite WAL database file (default: sace.db)\n  \
                     --adapter-cmd <bin>    Language adapter executable (default: node)\n  \
                     --adapter-arg <arg>    Argument to pass to adapter (repeatable)\n  \
                     --import <dir>         One-time import of repo directory if DB has no `main` ref\n  \
                     --repo-root <dir>      Source repo root for external tsconfig/node_modules resolution\n  \
                     --cache-cap <n>        Bounded LRU RAM snapshot cache capacity (default: 32)\n  \
                     --tx-warn-threshold <n> Soft advisory in staging results once a tx holds >= n\n                         \
                     staged items (default: 20, 0 = off); never blocks a commit\n  \
                     --language <name>      Adapter language label (default: typescript)\n  \
                     --tool-profile <p>     Tool profile: sgp (the `sgp` pipeline only; every other\n                         \
                     tools/call is refused) | core (daily coding tools) | full\n                         \
                     (every tool) | graph (symbol tools). Default:\n                         \
                     $SACE_TOOL_PROFILE, then sgp. Under core / full / graph,\n                         \
                     hidden tools stay callable by name\n  \
                     --agent-id <id>        Commit author of this server's transactions (else\n                         \
                     $SACE_AGENT_ID, else --session-id, else the MCP initialize\n                         \
                     clientInfo.name, else `stdio-session`)\n  \
                     --session-id <id>      Session key for stale-contract warnings (default:\n                         \
                     stdio-session); also the author fallback\n  \
                     --adapter <lang>=<cmd>[,<arg>...]\n                         \
                     Polyglot route (repeatable; overrides --adapter-cmd/--adapter-arg/--language).\n                         \
                     Args are comma-separated, or give a JSON argv: <lang>=[\"cmd\",\"arg\"].\n                         \
                     Every route runs in ONE server/DB behind a router that slices each\n                         \
                     language's view and checks `@sace-contract` cross-language contracts.\n                         \
                     e.g. --adapter typescript=node,adapters/ts/dist/index.js \\\n                         \
                          --adapter rust=adapters/rs/target/debug/sace-adapter-rs \\\n                         \
                          --adapter python=python3,-B,adapters/py/sace_adapter_py.py\n                         \
                     --adapter markdown=builtin: in-process .md/.mdc adapter (no sidecar);\n                         \
                     link ratchet via $SACE_MD_LINK_RATCHET (baseline-delta|touched-section|strict)\n                         \
                     --adapter text=builtin[:<pattern>,...]: in-process lossless passthrough FALLBACK\n                         \
                     for files no configured adapter owns ($SACE_TEXT_EXTENSIONS or the given\n                         \
                     .ext / file name / glob list; `+` appends to the defaults). With --adapter routes,\n                         \
                     text=builtin:** is added unless a text route is supplied or\n                         \
                     --no-default-text is set"
                );
                return Ok(());
            }
            _ => i += 1,
        }
    }

    // Fail on a typo before spawning anything rather than silently advertising every tool.
    let env_profile = env::var(sace_mcp::tool_profiles::TOOL_PROFILE_ENV).ok();
    let tool_profile =
        sace_mcp::ToolProfile::resolve(tool_profile_arg.as_deref(), env_profile.as_deref())
            .map_err(|e| {
                format!(
                    "--tool-profile / ${}: {e}",
                    sace_mcp::tool_profiles::TOOL_PROFILE_ENV
                )
            })?;

    if adapter_args.is_empty() && adapter_cmd == "node" {
        adapter_args.push("adapters/ts/dist/index.js".to_string());
    }

    let effective_root = repo_root.clone().or_else(|| import_dir.clone());
    let mut env_pairs: Vec<(&str, &str)> = Vec::new();
    if let Some(ref root) = effective_root {
        env_pairs.push(("SACE_REPO_ROOT", root.as_str()));
    }

    let adapter: Box<dyn LanguageAdapter> = if specs.is_empty() {
        let arg_refs: Vec<&str> = adapter_args.iter().map(String::as_str).collect();
        Box::new(
            StdioAdapter::spawn_with_env(
                language,
                SoundnessMode::StaticSound,
                &adapter_cmd,
                &arg_refs,
                &env_pairs,
            )
            .map_err(|e| format!("failed to spawn language adapter sidecar: {e}"))?,
        )
    } else {
        if default_text_fallback
            && !specs
                .iter()
                .any(|spec| spec.language == sace_adapter_text::LANGUAGE)
        {
            specs.push(AdapterSpec {
                language: sace_adapter_text::LANGUAGE.to_owned(),
                program: sace_adapter_text::CATCH_ALL_BUILTIN.to_owned(),
                args: Vec::new(),
            });
        }
        let mut router = RouterAdapter::new();
        let builtin_md = register_builtins(&mut router, &specs)?;
        for spec in specs.iter().filter(|s| !is_builtin(s)) {
            let arg_refs: Vec<&str> = spec.args.iter().map(String::as_str).collect();
            let mode = catalog::soundness(&spec.language);
            let child = StdioAdapter::spawn_with_env(
                spec.language.clone(),
                mode,
                &spec.program,
                &arg_refs,
                &env_pairs,
            )
            .map_err(|e| format!("failed to spawn `{}` adapter sidecar: {e}", spec.language))?;
            router.register_with_mode(spec.language.clone(), Box::new(child), mode);
        }
        if let Some(lang) = router.fallback() {
            eprintln!("[sace-mcp] fallback route: {lang} (builtin lossless passthrough)");
        }
        if builtin_md {
            let mut md = MarkdownAdapter::from_env()?;
            if let Some(ref root) = effective_root {
                md = md.with_repo_root(root);
            }
            let mut langs = router.languages().join(", ");
            if !langs.is_empty() {
                langs.push_str(" + ");
            }
            eprintln!(
                "[sace-mcp] polyglot router: {langs}markdown (builtin, link ratchet: {})",
                md.ratchet().as_str()
            );
            if router.languages().is_empty() {
                Box::new(MarkdownOverlay::markdown_only(md))
            } else {
                Box::new(MarkdownOverlay::new(Box::new(router), md))
            }
        } else {
            eprintln!(
                "[sace-mcp] polyglot router: {}",
                router.languages().join(", ")
            );
            Box::new(router)
        }
    };

    let mut store = SqliteStore::open(&db_path, cache_cap)
        .map_err(|e| format!("failed to open SQLite WAL store {db_path}: {e}"))?;

    if let Ok(cid) = store.get_ref("main") {
        eprintln!("[sace-mcp] ready (existing db): db={db_path} main={cid} cache_cap={cache_cap}");
    } else if let Some(dir) = import_dir {
        let imported = adapter
            .import_repo(&dir)
            .map_err(|e| format!("failed to import repository {dir}: {e}"))?;
        // The root commit is authored by the configured agent (--agent-id > $SACE_AGENT_ID),
        // `system` only when none is set, and stamped by the injected clock.
        let author = agent_id
            .clone()
            .or_else(|| env::var("SACE_AGENT_ID").ok())
            .filter(|a| !a.trim().is_empty())
            .unwrap_or_else(|| "system".to_string());
        let cid = import_root(&mut store, imported, &author, &dir)
            .map_err(|e| format!("failed to initialize main ref: {e}"))?;
        match git_head_sha(&dir) {
            Some(sha) => match store.record_git_sha(&sha, &cid) {
                Ok(()) => eprintln!("[sace-mcp] git HEAD {sha} -> {cid}"),
                Err(e) => eprintln!("[sace-mcp] could not record git SHA {sha}: {e}"),
            },
            None => {
                eprintln!("[sace-mcp] {dir}: no clean git HEAD; import not mapped to a git SHA");
            }
        }
        eprintln!("[sace-mcp] ready (imported): db={db_path} main={cid} cache_cap={cache_cap}");
    } else {
        eprintln!("[sace-mcp] ready: db={db_path} cache_cap={cache_cap}");
    }

    let mut server = McpServer::new(2, 10)
        .with_tx_warn_threshold(tx_warn_threshold)
        .with_tool_profile(tool_profile)
        // The stdio binary is an external boundary: under `sgp` only `sgp` is callable.
        .with_enforce_tool_profile(true);
    eprintln!("[sace-mcp] tool profile: {tool_profile}");
    if let Some(root) = effective_root {
        server = server.with_repo_root(root);
    }
    // Author precedence: --agent-id > $SACE_AGENT_ID > --session-id > clientInfo.name > session.
    let forced_author = agent_id
        .or_else(|| env::var("SACE_AGENT_ID").ok())
        .or_else(|| session_id.clone())
        .filter(|a| !a.trim().is_empty());
    if let Some(author) = forced_author {
        server = server.with_agent_id(author);
    }
    let session = session_id.unwrap_or_else(|| "stdio-session".to_string());
    let stdin = io::stdin();
    let mut stdout = io::stdout();

    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Ok(msg) = serde_json::from_str::<Value>(trimmed) else {
            continue;
        };
        if let Some(reply) = server.handle_jsonrpc(&mut store, adapter.as_ref(), &session, &msg) {
            match serde_json::to_string(&reply) {
                Ok(text) => {
                    // A closed stdout means the client went away: stop serving.
                    if writeln!(stdout, "{text}")
                        .and_then(|()| stdout.flush())
                        .is_err()
                    {
                        break;
                    }
                }
                Err(e) => eprintln!("[sace-mcp] dropping unserializable reply: {e}"),
            }
        }
    }
    Ok(())
}

/// Create the root `main` commit for an `--import` of `dir`, authored by `author`, with an
/// `initial import` message and a [`sace_mcp::SystemClock`] timestamp.
fn import_root(
    store: &mut SqliteStore,
    imported: sace_model::Snapshot,
    author: &str,
    dir: &str,
) -> Result<String, sace_engine::StoreError> {
    use sace_engine::{Clock as _, ObjectStore as _};
    let snap_id = store.put_snapshot(imported)?;
    let root = sace_model::Commit::new(
        vec![],
        snap_id,
        author,
        0,
        std::collections::BTreeSet::new(),
    )
    .with_meta(
        Some(format!("initial import of {dir}")),
        Some(sace_mcp::SystemClock.now_ms()),
    );
    let cid = store.put_commit(root)?;
    store.cas_ref("main", None, cid.clone())?;
    Ok(cid)
}

/// Full SHA of `dir`'s Git `HEAD` when `dir` is inside a work tree with no tracked changes
/// (an import of a dirty tree is not that commit, so it is not mapped).
fn git_head_sha(dir: &str) -> Option<String> {
    let git = |args: &[&str]| {
        sace_host::command("git")
            .arg("-C")
            .arg(dir)
            .args(args)
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
    };
    let sha = git(&["rev-parse", "--verify", "HEAD^{commit}"])?;
    let dirty = git(&["status", "--porcelain", "--untracked-files=no"])?;
    (dirty.is_empty() && !sha.is_empty()).then_some(sha)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn router_for(raw: &[&str]) -> Result<(RouterAdapter, bool), String> {
        let specs = raw
            .iter()
            .map(|r| parse_adapter_spec(r))
            .collect::<Result<Vec<_>, _>>()?;
        let mut router = RouterAdapter::new();
        let md = register_builtins(&mut router, &specs)?;
        Ok((router, md))
    }

    fn lang(router: &RouterAdapter, path: &str) -> Option<String> {
        router.language_for_path(path)
    }

    #[test]
    fn text_builtin_is_a_fallback_below_every_specific_builtin() {
        // The text spec comes FIRST and selects the specific adapters' extensions too: priority
        // must not depend on flag order.
        let (router, md) = router_for(&[
            "text=builtin:.toml,.sql,.lean,.nix,.css",
            "config=builtin",
            "sql=builtin",
            "css=builtin",
        ])
        .unwrap();
        assert!(!md);
        assert_eq!(router.fallback(), Some("text"));
        assert_eq!(lang(&router, "Cargo.toml").as_deref(), Some("config"));
        assert_eq!(lang(&router, "db/001.sql").as_deref(), Some("sql"));
        assert_eq!(lang(&router, "web/a.css").as_deref(), Some("css"));
        assert_eq!(lang(&router, "proofs/A.lean").as_deref(), Some("text"));
        assert_eq!(lang(&router, "flake.nix").as_deref(), Some("text"));
        assert_eq!(
            lang(&router, "notes.txt"),
            None,
            "explicit list replaces defaults"
        );
        assert_eq!(lang(&router, "src/lib.rs"), None);
    }

    #[test]
    fn text_builtin_never_takes_markdown_from_the_overlay() {
        let (router, md) = router_for(&["markdown=builtin", "text=builtin:+.md,.toml"]).unwrap();
        assert!(md);
        assert_eq!(lang(&router, "README.md"), None, "owned by MarkdownOverlay");
        assert_eq!(lang(&router, "docs/GUIDE.MD"), None, "any case");
        assert_eq!(lang(&router, "notes.txt").as_deref(), Some("text"));
        // No config adapter configured: the text route may take Cargo.toml.
        assert_eq!(lang(&router, "Cargo.toml").as_deref(), Some("text"));
    }

    #[test]
    fn without_text_builtin_unconfigured_files_fail_closed() {
        let (router, _) = router_for(&["config=builtin", "sql=builtin"]).unwrap();
        assert_eq!(router.fallback(), None);
        for path in ["notes.txt", "flake.nix", "proofs/A.lean", "README.md"] {
            assert_eq!(lang(&router, path), None, "{path}");
        }
        assert!(router.parse_symbol_in_language("text", "x\n").is_err());
    }

    #[test]
    fn malformed_builtin_specs_are_rejected_before_spawning() {
        for raw in [
            "text=builtin:",
            "text=builtin:/abs/*.txt",
            "text=builtin,.lean",
            "css=builtin:.scss",
            "cobol=builtin",
        ] {
            assert!(router_for(&[raw]).is_err(), "{raw}");
        }
        // A sidecar named `text` is still a sidecar, not the built-in.
        let spec = parse_adapter_spec("text=python3,my_text_adapter.py").unwrap();
        assert!(!is_builtin(&spec));
    }
}
