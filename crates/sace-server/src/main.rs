//! `sace-server` CLI binary (`serve`, `token`, `repo`, `proxy`, `apply-delta`).

use sace_server::auth::{Role, TokenStore};
use sace_server::promote;
use sace_server::registry::{
    AddAdaptersRequest, RegistryConfig, RepoRegistry, parse_adapter_specs,
};
use sace_server::tls::{TlsConfig, load_server_config, serve_http, serve_https};
use sace_server::{AppState, ServerConfig, build_router, metrics};
use serde_json::json;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Duration;
use tokio::net::TcpListener;
use tokio::sync::watch;

pub(crate) fn main() -> ExitCode {
    // The in-process Rust adapter's direct-`rustc` engine runs THIS executable as Cargo's
    // `RUSTC_WRAPPER` for flag capture: answer that before any argument parsing or runtime.
    if let Some(code) = sace_adapter_rs::rustc_wrapper_entry() {
        std::process::exit(code);
    }
    serve_main()
}

#[tokio::main]
async fn serve_main() -> ExitCode {
    sace_server::tls::install_crypto_provider();
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let raw = if raw.first().is_some_and(|arg| arg == "server") {
        &raw[1..]
    } else {
        &raw
    };
    match run(raw).await {
        Ok(code) => code,
        Err(e) => {
            eprintln!("sace-server: error: {e}");
            ExitCode::FAILURE
        }
    }
}

const USAGE: &str = "\
sace-server <command> [options]\n
Commands:
  serve        Run the multi-repo HTTPS/MCP server
                 --bind <addr:port> (127.0.0.1:8443)  --data-dir <dir> (./sace-data)
                 --cert <pem> --key <pem> [--client-ca <pem>] | --insecure-http
                 [--lease-ms <ms>] [--workers <n> (cores/2 clamped to 4..=16)]
                 [--adapter-idle-secs <secs> ($SACE_ADAPTER_IDLE_SECS, default 600, 0=off)]
                   Reap unused stdio language adapters after this many seconds
                 [--two-phase-max-symbols <n> (unlimited, 0=off)]
                 [--tx-warn-threshold <n> (20, 0=off): soft advisory once a tx stages >= n items]
                 [--memory-budget-mb <MiB> (min(70% RAM, 80% cgroup memory.max))]: Compile /
                 Test admission budget, auto-throttled by memory pressure; 429 + Retry-After
                 beyond it (reads and edits are never throttled)
                 [--test-slots <n> (cores/4 clamped to 2..=4)]: concurrent Cargo run_tests per
                   repo, each in its own CARGO_TARGET_DIR (non-Cargo runs never wait on them)
                 [--tool-profile sgp|core|full|graph]: MCP tool profile. Default: $SACE_TOOL_PROFILE,
                   then sgp (only the `sgp` tool is listed and callable). Clients override it
                   per request with ?profile=. Under core|full|graph, hidden tools stay
                   callable; role checks are unchanged
                 [--group-commit-window-ms <ms> (0)] [--group-commit-max-batch <n> (16)]:
                   GroupCommitter config (RepoCommitter::group_committer); SqliteStore repos are
                   Ineligible and keep committing through the O(k) two-phase path
                 [--remote-workers <http://host:port,...> (--worker-token <tok> | $SACE_WORKER_TOKEN)
                   [--worker-generation <n> (1)] [--remote-worker-timeout-ms <ms> (300000)]]:
                   run every Phase 1 validation on stateless remote workers (fail-closed)
                 [--blob-store local|s3 (local, $SACE_BLOB_STORE)]: content-addressed store for
                   large / binary uploads, checked at startup (unreachable = startup fails)
                   local: [--blob-dir <dir> (<data-dir>/blobs, $SACE_BLOB_DIR)]
                   s3:    --s3-endpoint <url> ($SACE_S3_ENDPOINT, e.g. http://127.0.0.1:9100 for RustFS)
                          --s3-access-key <key> ($SACE_S3_ACCESS_KEY)
                          --s3-secret-key <secret> ($SACE_S3_SECRET_KEY, never logged; prefer the env)
                          [--s3-bucket <name> (sace-blobs, $SACE_S3_BUCKET)]
                          [--s3-region <region> (us-east-1, $SACE_S3_REGION)]
                          [--s3-public-endpoint <url> ($SACE_S3_PUBLIC_ENDPOINT)]
                          [--s3-prefix <prefix> ($SACE_S3_PREFIX)]
                          [--s3-create-bucket ($SACE_S3_CREATE_BUCKET=1|true)]
               serve --worker-mode --adapter <spec>... (--worker-token <tok> | $SACE_WORKER_TOKEN)
                 [--root <path>] [--bind <addr:port> (127.0.0.1:8444)] [--worker-generation <n> (1)]
                 [--cert <pem> --key <pem>]: stateless remote compiler worker
                   (POST /v1/worker/validate, GET /v1/worker/health)
  token        Mint, list, or revoke scoped Bearer tokens
                 token create --data-dir <dir> --agent <id> --role read|commit|admin --repo <id|*>...
                   [--allow-path <GLOB>]... [--deny-path <GLOB>]... [--allow-protected]
                   read: graph queries; commit (alias agent): + stage, commit, branches,
                   run_tests, PR export, REST git pull; admin: + host-path tools (pull_from_git, export_git,
                   sync_from_git, slice_pr, gc_sweep) and repo / adapter administration
                 token list   --data-dir <dir>
                 token revoke --data-dir <dir> <token_id>
  repo         Register, list, inspect, pin, or add adapters to repositories
                 repo register --data-dir <dir> --id <repo> [--root <path>]
                               [--adapter <spec>]... [--no-default-text] [--import [--agent <id>]] [--no-pin]
                               defaults to text=builtin:** for unadapted text files,
                               unless a text route is supplied or --no-default-text is set
                 repo add-adapter --data-dir <dir> --id <repo> --adapter <spec> [--adapter <spec>]...
                               [--no-promote] [--agent <id>] [--no-pin]
                               register adapter(s) on a live repo and promote matching containers
                               on `main` in place (byte-exact gate, fail-closed, one commit)
                 repo list     --data-dir <dir>
                 repo show     --data-dir <dir> --id <repo>
                               the repo's adapters with their pinned bundle hash and pin state
                 repo config check <file> [--local] [--data-dir <dir> --id <repo>]
                               validate a sace.toml draft (or, with --local, a local.toml); with
                               --id also against the repo's `main` snapshot, local values and
                               host checkout. Exits 1 when it is invalid
                 repo config show --data-dir <dir> --id <repo>
                               the repo's committed sace.toml (read from `main`), its local.toml
                               and what they report
                 repo pin      --data-dir <dir> --id <repo> [--language <lang>]...
                               (re-)pin stdio adapters from their source commands: the explicit
                               step that promotes a rebuilt adapter; a running `serve` hot-swaps
               stdio adapters are pinned into <dir>/adapters/<lang>@<hash>/ at register /
               add-adapter time and run from there (--no-pin runs the source path directly)
               <spec> = lang=builtin | lang=program[,arg...] | lang=[\"program\",\"arg\",...]
  proxy        Stdio-to-HTTPS MCP bridge for local clients
                 proxy --url <https://...> (--token <tok> | $SACE_TOKEN) [--ca <pem>] [--max-retries <n>]
                       [--call-timeout-secs <s> (4200; 0 = none)]
                   fails fast on a server protocol/minor-version mismatch, answers a call that
                   gets no reply or progress within the timeout with an error, and transparently
                   re-initializes after SESSION_NOT_FOUND (server restarted with a new key)
  apply-delta  Fetch and overlay a tx/snapshot delta inside a VM
                 apply-delta --url <https://.../delta> (--token <tok> | $SACE_TOKEN) --out <dir>
                             [--ca <pem>] [--max-retries <n>]
  git          Git sync status / pull against a running `serve` (Bearer auth)
                 git status --url <http(s)://host:port> --repo <id> (--token <tok> | $SACE_TOKEN)
                            [--target-ref main] [--tracking-ref origin-main] [--ca <pem>]
                            [--max-retries <n> (3)]
                 git pull   --url <http(s)://host:port> --repo <id> (--token <tok> | $SACE_TOKEN)
                            [--remote origin] [--branch main] [--tracking-ref origin-main]
                            [--target-ref main] [--from <sha>] [--no-fetch] [--ca <pem>]
                            [--max-retries <n> (0)]
                   exits 2 (conflicting symbol_ids on stderr) when the pull did not merge
  doctor       End-to-end health check of a running server, for agents to gate on
                 doctor --runtime --url <http(s)://host:port> --repo <id> (--token <tok> | $SACE_TOKEN)
                        [--ca <pem>] [--data-dir <server data dir>] [--min-role read|commit|admin (read)]
                        [--target-ref main] [--tracking-ref origin-main] [--remote origin]
                        [--test-command <program> [--test-arg <arg>]... (git --version) | --no-run-tests]
                        [--timeout-ms <ms> (30000)] [--run-tests-timeout-ms <ms> (300000)] [--json]
                   checks server, mcp (fresh proxy), token, git, repo_root, adapters, run_tests;
                   one line per check with a fix hint (or --json); exits 1 if any check FAILs
  upgrade      Upgrade a running server in one command, rolling back on failure
                 upgrade --from <new binary> --data-dir <dir> --url <http(s)://host:port>
                         --repo <id> (--token <tok> | $SACE_TOKEN) [--ca <pem>]
                         [--binary <installed binary> (this executable)]
                         [--restart-command <program> [--restart-arg <arg>]... (the recorded serve
                          argv and environment; `sace service` servers restart through it)]
                         [--stop-command <program> [--stop-arg <arg>]...: stop through another
                          supervisor (systemd, launchd, ...); needs --restart-command]
                         [--pid <running server pid> (from <dir>/serve.json)]
                         [--stop-timeout-ms <ms> (20000)] [--start-timeout-ms <ms> (60000)]
                         [--min-role read|commit|admin] [--test-command <program> [--test-arg <arg>]...
                         | --no-run-tests] [--run-tests-timeout-ms <ms> (300000)]
                         [--stop-stale-proxies] [--force] [--json]
                   stop -> back up DBs -> swap binary (rename, then copy) -> restart -> smoke test
                   (doctor checks) -> report stale proxies; restores the old binary and data if the
                   new server fails to start or the smoke test fails; exits 1 unless upgraded";

/// Token store file inside `--data-dir`, shared by `serve` and `token ...`.
const TOKENS_FILE: &str = "tokens.json";

/// Token mutations are persisted to disk; a running `serve` live-reloads `tokens.json`.
const RESTART_NOTE: &str = "sace-server: note: a running `serve` picks up token changes (incl. \
     revocations) within a few seconds, or at once via `POST /v1/admin/reload`";

/// How often `serve` reaps expired transaction leases (durable rows AND MCP engine txs).
const REAP_INTERVAL: Duration = Duration::from_secs(5);

/// How often `serve` checks `tokens.json` / `registry.json` for out-of-process edits.
const RELOAD_INTERVAL: Duration = Duration::from_secs(2);

/// A user-facing CLI failure (printed as `sace-server: error: ...`, exit code 1).
#[derive(Debug)]
struct CliError(String);

impl std::fmt::Display for CliError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

fn err<T>(msg: impl Into<String>) -> Result<T, CliError> {
    Err(CliError(msg.into()))
}

// `CliError` deliberately does not implement `Error`, so this blanket impl is coherent.
impl<E: std::error::Error> From<E> for CliError {
    fn from(e: E) -> Self {
        Self(e.to_string())
    }
}

/// Parsed `--flag value` / `--flag=value` options (repeatable) plus positional arguments.
#[derive(Debug, Default)]
struct Args {
    opts: BTreeMap<String, Vec<String>>,
    flags: Vec<String>,
    positional: Vec<String>,
}

impl Args {
    /// Parse `raw`; `bool_flags` lists the options that take no value.
    fn parse(raw: &[String], bool_flags: &[&str], value_opts: &[&str]) -> Result<Self, CliError> {
        let mut args = Self::default();
        let mut iter = raw.iter();
        while let Some(arg) = iter.next() {
            let Some(name) = arg.strip_prefix("--") else {
                args.positional.push(arg.clone());
                continue;
            };
            let (name, inline) = match name.split_once('=') {
                Some((n, v)) => (n, Some(v.to_string())),
                None => (name, None),
            };
            if bool_flags.contains(&name) {
                if inline.is_some() {
                    return err(format!("--{name} takes no value"));
                }
                args.flags.push(name.to_string());
            } else if value_opts.contains(&name) {
                let value = match inline {
                    Some(v) => v,
                    None => iter
                        .next()
                        .cloned()
                        .ok_or_else(|| CliError(format!("--{name} requires a value")))?,
                };
                args.opts.entry(name.to_string()).or_default().push(value);
            } else {
                return err(format!("unknown option --{name}"));
            }
        }
        Ok(args)
    }

    fn opt(&self, name: &str) -> Option<&str> {
        self.opts
            .get(name)
            .and_then(|v| v.last())
            .map(String::as_str)
    }

    fn required(&self, name: &str) -> Result<&str, CliError> {
        self.opt(name)
            .ok_or_else(|| CliError(format!("missing required --{name}")))
    }

    fn all(&self, name: &str) -> Vec<String> {
        self.opts.get(name).cloned().unwrap_or_default()
    }

    fn flag(&self, name: &str) -> bool {
        self.flags.iter().any(|f| f == name)
    }

    fn data_dir(&self) -> PathBuf {
        PathBuf::from(self.opt("data-dir").unwrap_or("./sace-data"))
    }

    fn parsed<T: std::str::FromStr>(&self, name: &str, default: T) -> Result<T, CliError> {
        self.opt(name).map_or(Ok(default), |raw| {
            raw.parse()
                .map_err(|_| CliError(format!("invalid --{name} `{raw}`")))
        })
    }

    fn no_positional(&self, cmd: &str) -> Result<(), CliError> {
        match self.positional.first() {
            Some(extra) => err(format!("unexpected argument `{extra}` for `{cmd}`")),
            None => Ok(()),
        }
    }
}

fn print_json(value: &serde_json::Value) -> Result<(), CliError> {
    println!("{}", serde_json::to_string_pretty(value)?);
    Ok(())
}

async fn shutdown_signal() {
    let ctrl_c = async {
        if tokio::signal::ctrl_c().await.is_err() {
            std::future::pending::<()>().await;
        }
    };
    #[cfg(unix)]
    let terminate = async {
        match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            Ok(mut sigterm) => {
                sigterm.recv().await;
            }
            Err(_) => std::future::pending::<()>().await,
        }
    };
    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();
    tokio::select! {
        () = ctrl_c => {}
        () = terminate => {}
        () = sace_server::service::wait_for_shutdown() => {},
        () = managed_shutdown() => {}
    }
    eprintln!("sace-server: shutdown signal received, draining connections");
}

fn tls_from_args(args: &Args) -> Result<Option<TlsConfig>, CliError> {
    let cert = args.opt("cert");
    let key = args.opt("key");
    let client_ca = args.opt("client-ca").map(PathBuf::from);
    if args.flag("insecure-http") {
        if cert.is_some() || key.is_some() || client_ca.is_some() {
            return err("--insecure-http conflicts with --cert/--key/--client-ca");
        }
        return Ok(None);
    }
    match (cert, key) {
        (Some(cert), Some(key)) => Ok(Some(TlsConfig {
            cert_pem: PathBuf::from(cert),
            key_pem: PathBuf::from(key),
            client_ca_pem: client_ca,
        })),
        _ => err(
            "serve requires --cert and --key (TLS), or --insecure-http for plain HTTP behind a \
             TLS-terminating proxy / local dev",
        ),
    }
}

/// `serve`'s [`ServerConfig`]: every flag overrides [`ServerConfig::default`] verbatim. Without
/// `--workers`, the per-repo compiler pool is sized for this host by
/// [`sace_server::default_compiler_workers`], and Cargo `run_tests` slots by
/// [`sace_server::default_test_slots`].
fn serve_config(args: &Args) -> Result<ServerConfig, CliError> {
    let defaults = ServerConfig::default();
    let lease_ms: u64 = args.parsed("lease-ms", defaults.default_lease_ms)?;
    let workers: usize = args.parsed("workers", defaults.compiler_workers_per_repo)?;
    let test_slots: usize = args.parsed("test-slots", defaults.test_slots_per_repo)?;
    let adapter_idle_secs = if args.opt("adapter-idle-secs").is_some() {
        args.parsed("adapter-idle-secs", defaults.adapter_idle_secs)?
    } else {
        match std::env::var("SACE_ADAPTER_IDLE_SECS") {
            Ok(raw) => raw.parse().map_err(|_| {
                CliError("SACE_ADAPTER_IDLE_SECS must be a non-negative integer".to_owned())
            })?,
            Err(std::env::VarError::NotPresent) => defaults.adapter_idle_secs,
            Err(error) => return err(format!("cannot read SACE_ADAPTER_IDLE_SECS: {error}")),
        }
    };
    let memory_budget_mb = match args.opt("memory-budget-mb") {
        None => None,
        Some(raw) => match raw.trim().parse::<u64>() {
            Ok(mb) if mb > 0 => Some(mb),
            _ => {
                return err(format!(
                    "--memory-budget-mb must be a positive number of MiB, got `{raw}`"
                ));
            }
        },
    };
    let group_commit_max_batch: usize =
        args.parsed("group-commit-max-batch", defaults.group_commit_max_batch)?;
    if lease_ms == 0 || workers == 0 || test_slots == 0 || group_commit_max_batch == 0 {
        return err(
            "--lease-ms, --workers, --test-slots and --group-commit-max-batch must be greater than zero",
        );
    }
    // Fail closed on a typo instead of silently advertising every tool.
    let env_profile = std::env::var(sace_mcp::tool_profiles::TOOL_PROFILE_ENV).ok();
    let tool_profile =
        sace_mcp::ToolProfile::resolve(args.opt("tool-profile"), env_profile.as_deref()).map_err(
            |e| {
                CliError(format!(
                    "--tool-profile / ${}: {e}",
                    sace_mcp::tool_profiles::TOOL_PROFILE_ENV
                ))
            },
        )?;
    let remote_urls: Vec<String> = args
        .all("remote-workers")
        .iter()
        .flat_map(|v| v.split(','))
        .map(str::trim)
        .filter(|u| !u.is_empty())
        .map(str::to_string)
        .collect();
    let remote_workers = if remote_urls.is_empty() {
        None
    } else {
        let timeout_ms: u64 = args.parsed(
            "remote-worker-timeout-ms",
            sace_server::remote_worker::DEFAULT_REMOTE_WORKER_TIMEOUT_MS,
        )?;
        Some(Arc::new(sace_server::remote_worker::RemoteWorkerPool::new(
            &remote_urls,
            worker_token_arg(args)?,
            args.parsed("worker-generation", 1u64)?,
            Duration::from_millis(timeout_ms),
        )?))
    };
    let data_dir = args.data_dir();
    let blob_store = blob_store_config(args, &data_dir, &|var| std::env::var(var).ok())?;
    Ok(ServerConfig {
        bind_addr: args.opt("bind").unwrap_or(&defaults.bind_addr).to_string(),
        data_dir,
        default_lease_ms: lease_ms,
        compiler_workers_per_repo: workers,
        adapter_idle_secs,
        two_phase_max_symbols: args
            .parsed("two-phase-max-symbols", defaults.two_phase_max_symbols)?,
        tx_warn_threshold: args.parsed("tx-warn-threshold", defaults.tx_warn_threshold)?,
        test_slots_per_repo: test_slots,
        tool_profile,
        memory_budget_mb,
        group_commit_window_ms: args
            .parsed("group-commit-window-ms", defaults.group_commit_window_ms)?,
        group_commit_max_batch,
        remote_workers,
        blob_store: Some(blob_store),
        ..defaults
    })
}

/// The remote-worker bearer token: `--worker-token`, else `$SACE_WORKER_TOKEN` (non-empty).
fn worker_token_arg(args: &Args) -> Result<String, CliError> {
    let token = args
        .opt("worker-token")
        .map(str::to_string)
        .or_else(|| std::env::var("SACE_WORKER_TOKEN").ok())
        .unwrap_or_default();
    if token.is_empty() {
        return err(
            "--remote-workers / --worker-mode need --worker-token <tok> (or $SACE_WORKER_TOKEN)",
        );
    }
    Ok(token)
}

/// Actionable startup error for a blob store that cannot be built or is not ready.
fn blob_store_not_ready(
    config: &sace_server::blob_store::BlobStoreConfig,
    error: &sace_server::blob_store::BlobError,
) -> CliError {
    use sace_server::blob_store::BlobStoreConfig;
    let hint = match config {
        BlobStoreConfig::Local { .. } => {
            "check that the directory is writable or pass --blob-dir <dir>"
        }
        BlobStoreConfig::S3(_) => {
            "check that the endpoint is reachable (is RustFS / MinIO running?), the access / secret \
             key are valid and the bucket exists (or pass --s3-create-bucket)"
        }
    };
    CliError(format!(
        "blob store {} is not ready: {error}; {hint}",
        describe_blob_store(config)
    ))
}

/// One-line, credential-free description of a blob store for startup logs and errors.
fn describe_blob_store(config: &sace_server::blob_store::BlobStoreConfig) -> String {
    use sace_server::blob_store::BlobStoreConfig;
    match config {
        BlobStoreConfig::Local { root } => format!("local (dir {})", root.display()),
        BlobStoreConfig::S3(s3) => {
            let prefix = if s3.prefix.is_empty() {
                String::new()
            } else {
                format!(", prefix {}", s3.prefix)
            };
            format!(
                "s3 (endpoint {}, bucket {}, region {}{prefix}{})",
                s3.endpoint,
                s3.bucket,
                s3.region,
                if s3.create_bucket {
                    ", create-bucket"
                } else {
                    ""
                },
            )
        }
    }
}

/// `serve`'s blob store (#177): each `--blob-store` / `--blob-dir` / `--s3-*` flag wins over its
/// `$SACE_*` variable, which wins over the default. `env` is injected so tests never touch the
/// process environment. `--blob-store s3` without an endpoint, access key or secret key is
/// refused; the error names the missing flags, never a secret value.
fn blob_store_config(
    args: &Args,
    data_dir: &Path,
    env: &dyn Fn(&str) -> Option<String>,
) -> Result<sace_server::blob_store::BlobStoreConfig, CliError> {
    use sace_server::blob_store::{BlobStoreConfig, S3Config};
    let value = |flag: &str, var: &str| -> Option<String> {
        let given = args.opt(flag).map(str::to_string).or_else(|| env(var))?;
        let trimmed = given.trim();
        (!trimmed.is_empty()).then(|| trimmed.to_string())
    };
    let kind = value("blob-store", "SACE_BLOB_STORE").unwrap_or_else(|| "local".to_string());
    match kind.to_ascii_lowercase().as_str() {
        "local" => Ok(BlobStoreConfig::Local {
            root: value("blob-dir", "SACE_BLOB_DIR")
                .map_or_else(|| data_dir.join("blobs"), PathBuf::from),
        }),
        "s3" => {
            let endpoint = value("s3-endpoint", "SACE_S3_ENDPOINT");
            let access_key = value("s3-access-key", "SACE_S3_ACCESS_KEY");
            let secret_key = value("s3-secret-key", "SACE_S3_SECRET_KEY");
            let missing: Vec<&str> = [
                (
                    endpoint.is_none(),
                    "--s3-endpoint <url> ($SACE_S3_ENDPOINT)",
                ),
                (
                    access_key.is_none(),
                    "--s3-access-key <key> ($SACE_S3_ACCESS_KEY)",
                ),
                (
                    secret_key.is_none(),
                    "--s3-secret-key <secret> ($SACE_S3_SECRET_KEY)",
                ),
            ]
            .into_iter()
            .filter_map(|(absent, hint)| absent.then_some(hint))
            .collect();
            let (Some(endpoint), Some(access_key), Some(secret_key)) =
                (endpoint, access_key, secret_key)
            else {
                return err(format!("--blob-store s3 needs {}", missing.join(", ")));
            };
            let env_create = match env("SACE_S3_CREATE_BUCKET") {
                None => false,
                Some(raw) => match raw.trim().to_ascii_lowercase().as_str() {
                    "" | "0" | "false" | "no" | "off" => false,
                    "1" | "true" | "yes" | "on" => true,
                    _ => {
                        return err(format!(
                            "$SACE_S3_CREATE_BUCKET must be 1|true or 0|false, got `{raw}`"
                        ));
                    }
                },
            };
            Ok(BlobStoreConfig::S3(S3Config {
                endpoint,
                public_endpoint: value("s3-public-endpoint", "SACE_S3_PUBLIC_ENDPOINT"),
                bucket: value("s3-bucket", "SACE_S3_BUCKET")
                    .unwrap_or_else(|| "sace-blobs".to_string()),
                region: value("s3-region", "SACE_S3_REGION")
                    .unwrap_or_else(|| "us-east-1".to_string()),
                access_key,
                secret_key,
                create_bucket: args.flag("s3-create-bucket") || env_create,
                prefix: value("s3-prefix", "SACE_S3_PREFIX").unwrap_or_default(),
            }))
        }
        other => err(format!(
            "--blob-store / $SACE_BLOB_STORE must be `local` or `s3`, got `{other}`"
        )),
    }
}

/// `serve`'s value options for the content-addressed blob store (#177); `--s3-create-bucket` is
/// its only boolean flag.
const BLOB_STORE_OPTS: &[&str] = &[
    "blob-store",
    "blob-dir",
    "s3-endpoint",
    "s3-public-endpoint",
    "s3-bucket",
    "s3-region",
    "s3-access-key",
    "s3-secret-key",
    "s3-prefix",
];

async fn cmd_serve(raw: &[String]) -> Result<(), CliError> {
    // Before anything slow: a launcher that exits meanwhile would reparent this process.
    let supervisor = sace_server::service::supervisor();
    let value_opts: Vec<&str> = [
        "bind",
        "data-dir",
        "cert",
        "key",
        "client-ca",
        "lease-ms",
        "workers",
        "adapter-idle-secs",
        "two-phase-max-symbols",
        "tx-warn-threshold",
        "test-slots",
        "tool-profile",
        "memory-budget-mb",
        "group-commit-window-ms",
        "group-commit-max-batch",
        "remote-workers",
        "remote-worker-timeout-ms",
        "worker-token",
        "worker-generation",
        "adapter",
        "root",
    ]
    .into_iter()
    .chain(BLOB_STORE_OPTS.iter().copied())
    .collect();
    let args = Args::parse(
        raw,
        &["insecure-http", "worker-mode", "s3-create-bucket"],
        &value_opts,
    )?;
    args.no_positional("serve")?;
    let tls = tls_from_args(&args)?;
    if args.flag("worker-mode") {
        return cmd_worker(&args, tls.as_ref()).await;
    }
    let config = serve_config(&args)?;
    std::fs::create_dir_all(&config.data_dir)?;

    // Fail closed on bad TLS material BEFORE binding the port.
    let server_tls = tls.as_ref().map(load_server_config).transpose()?;
    let auth = TokenStore::load_from_file(config.data_dir.join(TOKENS_FILE))?;
    let registry = open_serve_registry(&config)?;
    for entry in registry.list() {
        for warning in sace_server::adapter_pin::unpinned_warnings(&entry) {
            eprintln!("sace-server: warning: {warning}");
        }
    }
    // Fail fast (#177): an unreachable S3 endpoint or unwritable blob dir stops startup here,
    // before the port is bound, instead of failing the first upload. Never logs the secret key.
    let blob_config = config.blob_store.clone().unwrap_or_else(|| {
        sace_server::blob_store::BlobStoreConfig::default_local(&config.data_dir)
    });
    let blobs = sace_server::blob_store::AnyBlobStore::from_config(&blob_config)
        .map_err(|e| blob_store_not_ready(&blob_config, &e))?;
    blobs
        .ensure_ready()
        .await
        .map_err(|e| blob_store_not_ready(&blob_config, &e))?;
    eprintln!(
        "sace-server: blob store {}",
        describe_blob_store(&blob_config)
    );
    let state = AppState::new(
        config.clone(),
        Arc::new(auth),
        Arc::new(registry),
        Arc::new(metrics::ServerMetrics::new()),
    )
    // MCP sessions are stateless HMAC tokens under `{data-dir}/session.key`: they survive this
    // process. A corrupt key file fails startup instead of being regenerated.
    .with_session_key_dir(&config.data_dir)?
    .with_blob_store(Arc::new(blobs));
    let app = build_router(state.clone());

    let listener = TcpListener::bind(&config.bind_addr).await?;
    let addr = listener.local_addr()?;
    let scheme = if server_tls.is_some() {
        "https"
    } else {
        "http"
    };
    let mtls = tls.as_ref().is_some_and(|t| t.client_ca_pem.is_some());
    eprintln!(
        "sace-server: listening on {scheme}://{addr} (data-dir {}, mTLS {}, {} token(s), {} repo(s))",
        config.data_dir.display(),
        if mtls { "on" } else { "off" },
        state.auth.token_count(),
        state.registry.list().len(),
    );

    let scheduler = Arc::clone(&state.registry.config().scheduler);
    eprintln!(
        "sace-server: memory budget {} MiB for Compile / Test admission ({} compile slot(s)), \
         auto-throttled by memory pressure every {} ms",
        scheduler.static_budget_mb(),
        scheduler.compile_slots(),
        sace_server::pressure::SAMPLE_INTERVAL_MS,
    );

    // `<data-dir>/serve.json` lets `upgrade` (#140) find, stop and restart this server. It
    // stops it through the file `$SACE_MANAGED_STOP` names (what `sace down` writes), or
    // `<data-dir>/serve.stop` without one: no signals, so it works the same on Windows.
    let pid = std::process::id();
    let stop_file = sace_server::upgrade::serve_stop_file(&config.data_dir);
    record_serve_state(
        &config.data_dir,
        pid,
        &addr.to_string(),
        &stop_file,
        supervisor,
    );
    let (stop_reaper, reaper_stopped) = watch::channel(false);
    let pressure_loop = tokio::spawn(sace_server::pressure::run_pressure_loop(
        scheduler,
        sace_server::pressure::SystemPressureSampler::default(),
        reaper_stopped.clone(),
    ));
    let auto_sync = tokio::spawn(sace_server::auto_sync::run(
        state.clone(),
        reaper_stopped.clone(),
    ));
    let temp_root = std::env::temp_dir();
    // The repos' `gc_sweep` opt-in and test-target gate are registry instance state
    // (`open_serve_registry`); shutdown cleanup closes that same gate.
    let scratch = sace_server::scratch_maintenance::ScratchMaintenance::from_env(temp_root)
        .with_test_targets(Arc::clone(&state.registry.config().test_targets));
    let (stop_scratch, scratch_stopped) = watch::channel(false);
    let scratch_clock = Arc::clone(state.registry.clock());
    let scratch_task = tokio::spawn(scratch.clone().run(scratch_stopped, scratch_clock));
    let tls_app = app.clone();
    let tls_stop = reaper_stopped.clone();
    let sharing = tokio::spawn(async move {
        if let Err(error) = sace_server::cli::serve_shared(tls_app, tls_stop).await {
            eprintln!("sace-server: shared TLS listener failed: {error}");
        }
    });
    let reaper = tokio::spawn(reap_leases(state, reaper_stopped));
    let shutdown = async {
        shutdown_or_stop_file(stop_file).await;
        stop_scratch.send_replace(true);
    };
    let result = match server_tls {
        Some(server_tls) => serve_https(listener, server_tls, app, shutdown).await,
        None => serve_http(listener, app, shutdown).await,
    };
    stop_scratch.send_replace(true);
    stop_reaper.send_replace(true);
    // A panicked reaper must not mask the server result; it has nothing left to flush.
    let _reaper_done = reaper.await;
    let _pressure_done = pressure_loop.await;
    let _sync_done = auto_sync.await;
    let _sharing_done = sharing.await;
    if let Err(error) = scratch_task.await {
        eprintln!("sace-server: scratch maintenance task failed: {error}");
    }
    scratch.cleanup_on_exit().await;
    sace_server::upgrade::clear_serve_state(&config.data_dir, pid);
    result?;
    eprintln!("sace-server: stopped cleanly");
    Ok(())
}

/// Write `<data-dir>/serve.json` for `upgrade`. A failure only disables upgrades of this
/// process, so it is reported and serving continues.
fn record_serve_state(
    data_dir: &Path,
    pid: u32,
    bind: &str,
    stop_file: &Path,
    supervisor: Option<String>,
) {
    let exe = std::env::current_exe().unwrap_or_default();
    let state = sace_server::upgrade::ServeState {
        pid,
        exe_sha256: sace_server::upgrade::file_sha256(&exe).unwrap_or_default(),
        exe,
        args: std::env::args().skip(1).collect(),
        cwd: std::env::current_dir().unwrap_or_default(),
        bind: bind.to_string(),
        version: env!("CARGO_PKG_VERSION").to_string(),
        stop_file: Some(stop_file.to_path_buf()),
        supervisor,
        env: sace_server::upgrade::current_env(),
    };
    if let Err(e) = sace_server::upgrade::write_serve_state(data_dir, &state) {
        eprintln!(
            "sace-server: warning: cannot write serve.json ({e}); `upgrade` cannot restart this server"
        );
    }
}

/// Resolves on SIGINT / SIGTERM, a service stop, or once `stop_file` (see
/// [`sace_server::upgrade::serve_stop_file`]) exists.
async fn shutdown_or_stop_file(stop_file: PathBuf) {
    tokio::select! {
        () = shutdown_signal() => {}
        () = sace_server::upgrade::wait_for_stop_file(&stop_file) => {
            eprintln!("sace-server: {} requested a shutdown, draining connections", stop_file.display());
        }
    }
}

/// `serve --worker-mode`: a STATELESS remote compiler worker (no repos, no store, no txs) that
/// serves only `POST /v1/worker/validate` + `GET /v1/worker/health` with one warm, probed adapter
/// router, bearer-authenticated by `--worker-token` / `$SACE_WORKER_TOKEN`.
async fn cmd_worker(args: &Args, tls: Option<&TlsConfig>) -> Result<(), CliError> {
    let specs = parse_adapter_specs(&args.all("adapter"))?;
    if specs.is_empty() {
        return err("--worker-mode needs at least one --adapter <spec>");
    }
    let token = worker_token_arg(args)?;
    let generation: u64 = args.parsed("worker-generation", 1)?;
    let server_tls = tls.map(load_server_config).transpose()?;
    let root = args.opt("root").map(PathBuf::from);
    let adapter = sace_server::remote_worker::spawn_worker_adapter(&specs, root.as_deref())?;
    let app = sace_server::remote_worker::routes(sace_server::remote_worker::WorkerState::new(
        adapter, &token, generation,
    ));
    let listener = TcpListener::bind(args.opt("bind").unwrap_or("127.0.0.1:8444")).await?;
    let addr = listener.local_addr()?;
    let scheme = if server_tls.is_some() {
        "https"
    } else {
        "http"
    };
    eprintln!("sace-server: remote compiler worker on {scheme}://{addr} (generation {generation})");
    match server_tls {
        Some(server_tls) => serve_https(listener, server_tls, app, shutdown_signal()).await?,
        None => serve_http(listener, app, shutdown_signal()).await?,
    }
    eprintln!("sace-server: worker stopped cleanly");
    Ok(())
}

/// Background maintenance until `stop` flips to `true`: reap expired leases every
/// [`REAP_INTERVAL`] and live-reload admin files every [`RELOAD_INTERVAL`].
async fn reap_leases(state: AppState, mut stop: watch::Receiver<bool>) {
    let mut reap = tokio::time::interval(REAP_INTERVAL);
    reap.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
    let mut reload = tokio::time::interval(RELOAD_INTERVAL);
    reload.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
    loop {
        tokio::select! {
            _tick = reap.tick() => reap_open_repos(&state).await,
            _tick = reload.tick() => reload_admin_files(&state).await,
            _changed = stop.changed() => break,
        }
    }
}

/// One live-reload check of `tokens.json` + `registry.json` (file I/O on the blocking pool).
async fn reload_admin_files(state: &AppState) {
    let state = state.clone();
    match tokio::task::spawn_blocking(move || state.reload_changed_admin_files()).await {
        Ok(Ok(())) => {}
        // Logged once per bad file version (fingerprints are remembered); live state is kept.
        Ok(Err(e)) => eprintln!("sace-server: live reload rejected, keeping current state: {e}"),
        Err(e) => eprintln!("sace-server: live reload task failed: {e}"),
    }
}

/// Load the persisted multi-repo registry (`{data_dir}/registry.json`), creating `data_dir`.
fn open_registry(data_dir: &Path) -> Result<RepoRegistry, CliError> {
    RepoRegistry::open_at(data_dir).map_err(CliError::from)
}

fn cmd_token(raw: &[String]) -> Result<(), CliError> {
    let Some((sub, rest)) = raw.split_first() else {
        return err("usage: sace-server token <create|list|revoke> ...");
    };
    let args = if sub == "create" {
        Args::parse(
            rest,
            &["allow-protected"],
            &[
                "data-dir",
                "agent",
                "role",
                "repo",
                "allow-path",
                "deny-path",
            ],
        )?
    } else {
        Args::parse(rest, &[], &["data-dir", "agent", "role", "repo"])?
    };
    let data_dir = args.data_dir();
    let path = data_dir.join(TOKENS_FILE);
    match sub.as_str() {
        "create" => {
            args.no_positional("token create")?;
            let agent = args.required("agent")?;
            let role: Role = args.required("role")?.parse()?;
            let repos: Vec<String> = args
                .all("repo")
                .iter()
                .flat_map(|r| r.split(','))
                .map(str::trim)
                .filter(|r| !r.is_empty())
                .map(str::to_string)
                .collect();
            if repos.is_empty() {
                return err("missing required --repo <id|*> (repeatable or comma-separated)");
            }
            std::fs::create_dir_all(&data_dir)?;
            let store = TokenStore::load_from_file(&path)?;
            let minted = store.mint_scoped_token(
                agent,
                role,
                repos,
                args.all("allow-path"),
                args.all("deny-path"),
                args.flag("allow-protected"),
            )?;
            store.save_to_file(&path)?;
            eprintln!("{RESTART_NOTE}");
            eprintln!(
                "sace-server: token minted; the raw token is shown ONCE and is not recoverable"
            );
            print_json(&json!({
                "token_id": minted.token_id,
                "token": minted.token,
                "agent_id": minted.claims.agent_id,
                "role": minted.claims.role,
                "repos": minted.claims.repos,
                "allow_paths": minted.claims.allow_paths,
                "deny_paths": minted.claims.deny_paths,
                "allow_protected": minted.claims.can_access_protected(),
            }))
        }
        "list" => {
            args.no_positional("token list")?;
            let store = TokenStore::load_from_file(&path)?;
            let rows: Vec<_> = store
                .list_tokens()
                .into_iter()
                .map(|t| {
                    json!({
                        "token_id": t.token_id,
                        "agent_id": t.agent_id,
                        "role": t.role,
                        "repos": t.repos,
                        "allow_paths": t.allow_paths,
                        "deny_paths": t.deny_paths,
                        "allow_protected": t.allow_protected || t.role == Role::Admin,
                        "revoked": t.revoked,
                    })
                })
                .collect();
            print_json(&json!(rows))
        }
        "revoke" => {
            let [token_id] = args.positional.as_slice() else {
                return err("usage: sace-server token revoke --data-dir <dir> <token_id>");
            };
            let store = TokenStore::load_from_file(&path)?;
            let was_live = store.revoke_token(token_id)?;
            store.save_to_file(&path)?;
            eprintln!("{RESTART_NOTE}");
            print_json(&json!({ "token_id": token_id, "revoked": true, "was_live": was_live }))
        }
        other => err(format!(
            "unknown token subcommand `{other}` (expected create, list, revoke)"
        )),
    }
}

fn cmd_repo(raw: &[String]) -> Result<(), CliError> {
    let Some((sub, rest)) = raw.split_first() else {
        return err("usage: sace-server repo <register|list> ...");
    };
    let args = Args::parse(
        rest,
        &[
            "import",
            "promote",
            "no-promote",
            "no-pin",
            "no-default-text",
        ],
        &["data-dir", "id", "root", "adapter", "agent", "language"],
    )?;
    args.no_positional("repo")?;
    if args.flag("no-pin") && !matches!(sub.as_str(), "register" | "add-adapter") {
        return err("--no-pin only applies to `repo register` and `repo add-adapter`");
    }
    if args.opt("language").is_some() && sub != "pin" {
        return err("--language only applies to `repo pin`");
    }
    if args.flag("no-default-text") && sub != "register" {
        return err("--no-default-text only applies to `repo register`");
    }
    match sub.as_str() {
        "add-adapter" => cmd_repo_add_adapter(&args),
        "show" => cmd_repo_show(&args),
        "pin" => cmd_repo_pin(&args),
        "register" => {
            if args.flag("promote") || args.flag("no-promote") {
                return err("--promote / --no-promote only apply to `repo add-adapter`");
            }
            let registry = cli_registry(&args, !args.flag("no-pin"), None)?;
            let id = args.required("id")?;
            let root = args
                .opt("root")
                .map(|r| {
                    std::fs::canonicalize(r).map_err(|e| CliError(format!("--root `{r}`: {e}")))
                })
                .transpose()?;
            // Same parser as `POST /v1/repos` `adapters`: the two can never drift.
            let adapters = sace_server::registry::registration_adapters(
                parse_adapter_specs(&args.all("adapter"))?,
                &registry.config().default_adapters,
                !args.flag("no-default-text"),
            );
            let (entry, commit_id) = if args.flag("import") {
                let Some(root) = root else {
                    return err("repo register --import requires --root <path>");
                };
                let agent = args.opt("agent").unwrap_or("sace-server");
                let outcome = registry.import_repo_with_adapters(id, &root, agent, adapters)?;
                (outcome.entry, Some(outcome.commit_id))
            } else {
                let entry = registry.new_entry(id, root, adapters)?;
                registry.register_repo(entry.clone())?;
                (entry, None)
            };
            eprintln!("{RESTART_NOTE_REPOS}");
            print_json(&json!({
                "repo_id": entry.repo_id,
                "db_path": entry.db_path,
                "repo_root": entry.repo_root,
                "adapters": entry.adapters,
                "pins": entry.pins,
                "imported_commit_id": commit_id,
                "registry": registry.registry_path(),
            }))
        }
        "list" => {
            let registry = open_registry(&args.data_dir())?;
            let rows: Vec<_> = registry
                .list()
                .into_iter()
                .map(|r| {
                    json!({
                        "repo_id": r.repo_id,
                        "db_path": r.db_path,
                        "repo_root": r.repo_root,
                    })
                })
                .collect();
            print_json(&json!(rows))
        }
        other => err(format!(
            "unknown repo subcommand `{other}` (expected register, add-adapter, list, show, pin)"
        )),
    }
}

/// `repo config check|show` (#142): validate a `sace.toml` / `local.toml` draft, or show what a
/// registered repo's `main` snapshot and local state hold. Nothing is written.
fn cmd_repo_config(raw: &[String]) -> Result<ExitCode, CliError> {
    use sace_server::repo_layout::{ConfigReport, read_local_text, snapshot_config_text};
    let Some((sub, rest)) = raw.split_first() else {
        return err("usage: sace-server repo config <check|show> ...");
    };
    let args = Args::parse(rest, &["local"], &["data-dir", "id"])?;
    // The repo's snapshot, local state and registered adapters, when `--id` names one.
    let repo = match args.opt("id") {
        None => None,
        Some(id) => {
            let registry = open_registry(&args.data_dir())?;
            let Some(entry) = registry.get_entry(id) else {
                return err(format!("repo `{id}` is not registered"));
            };
            let store = sace_store_sqlite::SqliteStore::open(&entry.db_path, 64)
                .map_err(|e| CliError(format!("cannot open `{}`: {e}", entry.db_path.display())))?;
            let (text, paths) = snapshot_config_text(&store, "main").map_err(CliError)?;
            let local = read_local_text(&args.data_dir(), id).map_err(CliError)?;
            Some((entry, text, paths, local))
        }
    };
    let report = match sub.as_str() {
        "check" => {
            let [file] = args.positional.as_slice() else {
                return err(
                    "usage: sace-server repo config check <file> [--local] [--data-dir <dir> --id <repo>]",
                );
            };
            let draft = std::fs::read_to_string(file)
                .map_err(|e| CliError(format!("cannot read `{file}`: {e}")))?;
            match (&repo, args.flag("local")) {
                (None, false) => ConfigReport::build(Some(&draft), None, None, &[], None),
                (None, true) => ConfigReport::build(None, None, Some(&draft), &[], None),
                (Some((entry, _, paths, local)), false) => ConfigReport::build(
                    Some(&draft),
                    Some(paths),
                    local.as_deref(),
                    &entry.adapters,
                    entry.repo_root.as_deref(),
                ),
                (Some((entry, text, paths, _)), true) => ConfigReport::build(
                    text.as_deref(),
                    Some(paths),
                    Some(&draft),
                    &entry.adapters,
                    entry.repo_root.as_deref(),
                ),
            }
        }
        "show" => {
            args.no_positional("repo config show")?;
            let Some((entry, text, paths, local)) = &repo else {
                return err("repo config show needs --data-dir <dir> --id <repo>");
            };
            ConfigReport::build(
                text.as_deref(),
                Some(paths),
                local.as_deref(),
                &entry.adapters,
                entry.repo_root.as_deref(),
            )
        }
        other => {
            return err(format!(
                "unknown repo config subcommand `{other}` (expected check, show)"
            ));
        }
    };
    print_json(&serde_json::to_value(&report)?)?;
    Ok(if report.ok() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

/// A CLI registry over `--data-dir`: `pin` turns on adapter pinning (#139), `max_workers` caps
/// the compiler routers a one-shot command spawns.
fn cli_registry(
    args: &Args,
    pin: bool,
    max_workers: Option<usize>,
) -> Result<RepoRegistry, CliError> {
    let mut config = RegistryConfig::new(args.data_dir());
    config.pin_adapters = pin;
    if let Some(workers) = max_workers {
        config.compiler.max_workers = workers;
    }
    Ok(RepoRegistry::open(config, Arc::new(sace_mcp::SystemClock))?)
}

/// `repo show`: one repo's entry with the pin state of every adapter (hashes the pinned bundles
/// and their sources, so it runs on demand rather than per request).
fn cmd_repo_show(args: &Args) -> Result<(), CliError> {
    let registry = open_registry(&args.data_dir())?;
    let id = args.required("id")?;
    let Some(entry) = registry.get_entry(id) else {
        return err(format!("repo `{id}` is not registered"));
    };
    print_json(&json!({
        "repo_id": entry.repo_id,
        "db_path": entry.db_path,
        "repo_root": entry.repo_root,
        "adapters": sace_server::adapter_pin::entry_pin_reports(&entry),
        "registry": registry.registry_path(),
    }))
}

/// `repo pin`: [`RepoRegistry::repin_adapters`], the explicit promotion of rebuilt adapters.
fn cmd_repo_pin(args: &Args) -> Result<(), CliError> {
    let registry = open_registry(&args.data_dir())?;
    let id = args.required("id")?;
    let outcomes = registry.repin_adapters(id, &args.all("language"))?;
    if outcomes.iter().any(|o| o.changed) {
        eprintln!("{RESTART_NOTE_ADAPTERS}");
    } else {
        eprintln!("sace-server: every selected adapter already runs its current source build");
    }
    print_json(&json!({
        "repo_id": id,
        "adapters": outcomes,
        "registry": registry.registry_path(),
    }))
}

/// `repo add-adapter`: the same spec parser and promotion engine as
/// `POST /v1/repos/{repo}/adapters` ([`RepoRegistry::add_adapters`]), run against the data dir
/// directly. A running `serve` hot-swaps the repo's adapters when it sees `registry.json`
/// change (within seconds, or at once via `POST /v1/admin/reload`).
fn cmd_repo_add_adapter(args: &Args) -> Result<(), CliError> {
    if args.flag("import") || args.opt("root").is_some() {
        return err("--import / --root only apply to `repo register`");
    }
    if args.flag("promote") && args.flag("no-promote") {
        return err("--promote conflicts with --no-promote");
    }
    let id = args.required("id")?;
    let adapters = promote::parse_adapter_specs(&args.all("adapter"))?;
    // One-shot CLI: one worker router is enough to validate and hand over.
    let registry = cli_registry(args, !args.flag("no-pin"), Some(1))?;
    let outcome = registry.add_adapters(
        id,
        AddAdaptersRequest {
            adapters,
            promote: !args.flag("no-promote"),
            agent_id: args.opt("agent").unwrap_or("sace-server").to_string(),
        },
    )?;
    eprintln!("{RESTART_NOTE_ADAPTERS}");
    print_json(&json!({
        "repo_id": outcome.repo_id,
        "adapters_added": promote::specs_json(&outcome.adapters_added),
        "adapters": promote::specs_json(&outcome.adapters),
        "promoted_containers": outcome.promoted_containers,
        "symbols_created": outcome.symbols_created,
        "commit_id": outcome.commit_id,
        "registry": registry.registry_path(),
    }))
}

/// `repo add-adapter` persisted a new adapter set; a running `serve` hot-swaps it.
const RESTART_NOTE_ADAPTERS: &str = "sace-server: note: a running `serve` hot-swaps the repo's \
     adapters within a few seconds (or at once via `POST /v1/admin/reload`); no restart needed";

async fn cmd_proxy(raw: &[String]) -> Result<(), CliError> {
    /// Upper bound of `--call-timeout-secs` (one week).
    const MAX_CALL_TIMEOUT_SECS: u64 = 7 * 24 * 60 * 60;
    let args = Args::parse(
        raw,
        &[],
        &["url", "token", "ca", "max-retries", "call-timeout-secs"],
    )?;
    args.no_positional("proxy")?;
    let cfg = sace_server::proxy::ProxyConfig {
        endpoint_url: args.required("url")?.to_string(),
        bearer_token: bearer_token_arg(&args)?,
        ca_pem: args.opt("ca").map(PathBuf::from),
        max_retries: args.parsed("max-retries", 3)?,
    };
    let call_timeout_secs: u64 = args.parsed(
        "call-timeout-secs",
        sace_server::proxy::DEFAULT_CALL_TIMEOUT.as_secs(),
    )?;
    if call_timeout_secs > MAX_CALL_TIMEOUT_SECS {
        return err(format!(
            "--call-timeout-secs must be at most {MAX_CALL_TIMEOUT_SECS} (0 disables the deadline)"
        ));
    }
    let call_timeout = (call_timeout_secs > 0).then(|| Duration::from_secs(call_timeout_secs));
    let client = sace_server::proxy::HttpMcpClient::new(&cfg)?;
    // stdout carries only JSON-RPC replies; diagnostics go to stderr.
    sace_server::proxy::run_stdio_client_with(client, call_timeout).await?;
    Ok(())
}

async fn cmd_apply_delta(raw: &[String]) -> Result<(), CliError> {
    let args = Args::parse(raw, &[], &["url", "token", "out", "ca", "max-retries"])?;
    args.no_positional("apply-delta")?;
    let cfg = sace_server::proxy::ProxyConfig {
        endpoint_url: args.required("url")?.to_string(),
        bearer_token: bearer_token_arg(&args)?,
        ca_pem: args.opt("ca").map(PathBuf::from),
        max_retries: args.parsed("max-retries", 3)?,
    };
    let out = PathBuf::from(args.required("out")?);
    let report = sace_server::proxy::fetch_and_apply_delta(&cfg, &cfg.endpoint_url, &out).await?;
    print_json(&serde_json::to_value(report)?)
}

/// Exit code of `git pull` when the server did not merge (`409` or `"merged": false`), distinct
/// from the generic failure code 1 so hooks and scripts can tell "resolve conflicts" apart.
const GIT_PULL_CONFLICT_EXIT: u8 = 2;

/// `git status|pull`: Git sync against a running `serve` (issue #58).
async fn cmd_git(raw: &[String]) -> Result<ExitCode, CliError> {
    let Some((sub, rest)) = raw.split_first() else {
        return err("missing git subcommand (expected status, pull)");
    };
    match sub.as_str() {
        "status" => {
            let (cfg, request) = git_status_args(&Args::parse(rest, &[], GIT_STATUS_OPTS)?)?;
            let report = sace_server::git_client::git_status(&cfg, &request).await?;
            print_json(&report)?;
            Ok(ExitCode::SUCCESS)
        }
        "pull" => {
            let (cfg, request) = git_pull_args(&Args::parse(rest, &["no-fetch"], GIT_PULL_OPTS)?)?;
            let outcome = sace_server::git_client::git_pull(&cfg, &request).await?;
            print_json(&outcome.body)?;
            if outcome.merged {
                return Ok(ExitCode::SUCCESS);
            }
            eprintln!(
                "sace-server: git pull did NOT merge (HTTP {}): {} conflicting symbol(s) need manual resolution",
                outcome.status,
                outcome.conflicts.len()
            );
            for symbol_id in &outcome.conflicts {
                eprintln!("  conflict: {symbol_id}");
            }
            Ok(ExitCode::from(GIT_PULL_CONFLICT_EXIT))
        }
        other => err(format!(
            "unknown git subcommand `{other}` (expected status, pull)"
        )),
    }
}

/// Value options of `git status`.
const GIT_STATUS_OPTS: &[&str] = &[
    "url",
    "repo",
    "token",
    "target-ref",
    "tracking-ref",
    "ca",
    "max-retries",
];

/// Value options of `git pull` (`--no-fetch` is its only flag).
const GIT_PULL_OPTS: &[&str] = &[
    "url",
    "repo",
    "token",
    "remote",
    "branch",
    "tracking-ref",
    "target-ref",
    "from",
    "ca",
    "max-retries",
];

/// Shared `--url` / `--repo` / token / `--ca` / `--max-retries` of `git status|pull`.
fn git_common_args(
    args: &Args,
    cmd: &str,
    default_retries: u32,
) -> Result<(sace_server::proxy::ProxyConfig, String), CliError> {
    args.no_positional(cmd)?;
    let url = args.required("url")?;
    if !(url.starts_with("http://") || url.starts_with("https://")) {
        return err(format!("--url `{url}` must start with http:// or https://"));
    }
    let repo = args.required("repo")?;
    if repo.trim().is_empty() {
        return err("--repo must not be empty");
    }
    let cfg = sace_server::proxy::ProxyConfig {
        endpoint_url: url.to_string(),
        bearer_token: bearer_token_arg(args)?,
        ca_pem: args.opt("ca").map(PathBuf::from),
        max_retries: args.parsed("max-retries", default_retries)?,
    };
    Ok((cfg, repo.to_string()))
}

/// A non-empty ref-like option, else `default`.
fn ref_arg(args: &Args, name: &str, default: &str) -> Result<String, CliError> {
    match args.opt(name) {
        Some(value) if value.trim().is_empty() => err(format!("--{name} must not be empty")),
        Some(value) => Ok(value.to_string()),
        None => Ok(default.to_string()),
    }
}

fn git_status_args(
    args: &Args,
) -> Result<
    (
        sace_server::proxy::ProxyConfig,
        sace_server::git_client::GitStatusRequest,
    ),
    CliError,
> {
    use sace_server::git_client::{DEFAULT_TARGET_REF, GitStatusRequest};
    let (cfg, repo) = git_common_args(args, "git status", 3)?;
    let request = GitStatusRequest {
        repo,
        target_ref: ref_arg(args, "target-ref", DEFAULT_TARGET_REF)?,
        tracking_ref: given_ref_arg(args, "tracking-ref")?,
    };
    Ok((cfg, request))
}

/// `--<name>` validated like [`ref_arg`], or `None` when absent so the server applies the repo's
/// `[bridges.git]` (#142) or its built-in default.
fn given_ref_arg(args: &Args, name: &str) -> Result<Option<String>, CliError> {
    args.opt(name)
        .is_some()
        .then(|| ref_arg(args, name, ""))
        .transpose()
}

/// A pull is not idempotent once sent, so it defaults to zero retries (`--max-retries` opts in).
fn git_pull_args(
    args: &Args,
) -> Result<
    (
        sace_server::proxy::ProxyConfig,
        sace_server::git_client::GitPullRequest,
    ),
    CliError,
> {
    use sace_server::git_client::{DEFAULT_TARGET_REF, GitPullRequest};
    let (cfg, repo) = git_common_args(args, "git pull", 0)?;
    let from = match args.opt("from") {
        Some(sha) if sha.trim().is_empty() => return err("--from must not be empty"),
        other => other.map(ToString::to_string),
    };
    let request = GitPullRequest {
        repo,
        remote: given_ref_arg(args, "remote")?,
        branch: given_ref_arg(args, "branch")?,
        tracking_ref: given_ref_arg(args, "tracking-ref")?,
        target_ref: ref_arg(args, "target-ref", DEFAULT_TARGET_REF)?,
        from,
        fetch: !args.flag("no-fetch"),
    };
    Ok((cfg, request))
}

/// Dispatch one CLI invocation; `Ok` carries the exit code (non-zero only for a `git pull` that
/// did not merge, see [`GIT_PULL_CONFLICT_EXIT`]).
async fn run(raw: &[String]) -> Result<ExitCode, CliError> {
    let Some((cmd, rest)) = raw.split_first() else {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    };
    match cmd.as_str() {
        "-h" | "--help" | "help" => {
            println!("{USAGE}");
            Ok(())
        }
        "serve" => cmd_serve(rest).await,
        "token" => cmd_token(rest),
        "repo" if rest.first().map(String::as_str) == Some("config") => {
            return cmd_repo_config(&rest[1..]);
        }
        "repo" => cmd_repo(rest),
        "proxy" => cmd_proxy(rest).await,
        "apply-delta" => cmd_apply_delta(rest).await,
        "git" => return cmd_git(rest).await,
        "doctor" => return cmd_doctor(rest).await,
        "upgrade" => return cmd_upgrade(rest).await,
        other => err(format!(
            "unknown command `{other}` (run `sace-server --help`)"
        )),
    }
    .map(|()| ExitCode::SUCCESS)
}

/// Value options of `doctor`.
const DOCTOR_OPTS: &[&str] = &[
    "url",
    "repo",
    "token",
    "ca",
    "data-dir",
    "min-role",
    "target-ref",
    "tracking-ref",
    "remote",
    "test-command",
    "test-arg",
    "timeout-ms",
    "run-tests-timeout-ms",
];

/// Value options of `upgrade` (its own plus the doctor's for the health gate and smoke test).
const UPGRADE_OPTS: &[&str] = &[
    "from",
    "binary",
    "restart-command",
    "restart-arg",
    "stop-command",
    "stop-arg",
    "pid",
    "stop-timeout-ms",
    "start-timeout-ms",
    "url",
    "repo",
    "token",
    "ca",
    "data-dir",
    "min-role",
    "target-ref",
    "tracking-ref",
    "remote",
    "test-command",
    "test-arg",
    "timeout-ms",
    "run-tests-timeout-ms",
];

/// `upgrade --from <binary>` (issue #140); see [`sace_server::upgrade`].
async fn cmd_upgrade(raw: &[String]) -> Result<ExitCode, CliError> {
    let args = Args::parse(
        raw,
        &["json", "no-run-tests", "stop-stale-proxies", "force"],
        UPGRADE_OPTS,
    )?;
    let from = PathBuf::from(args.required("from")?);
    let data_dir = PathBuf::from(args.required("data-dir")?);
    let mut doctor = doctor_config_from(&args)?;
    doctor.data_dir = Some(data_dir.clone());
    let binary = match args.opt("binary") {
        Some(path) => PathBuf::from(path),
        None => std::env::current_exe()?,
    };
    let restart = match args.opt("restart-command") {
        Some(program) => {
            let mut command = vec![program.to_string()];
            command.extend(args.all("restart-arg"));
            sace_server::upgrade::Restart::Command(command)
        }
        None if args.opt("restart-arg").is_some() => {
            return err("--restart-arg needs --restart-command");
        }
        None => sace_server::upgrade::Restart::Recorded,
    };
    let stop_command = match args.opt("stop-command") {
        Some(_) if args.opt("restart-command").is_none() => {
            return err("--stop-command needs --restart-command");
        }
        Some(program) => {
            let mut command = vec![program.to_string()];
            command.extend(args.all("stop-arg"));
            Some(command)
        }
        None if args.opt("stop-arg").is_some() => {
            return err("--stop-arg needs --stop-command");
        }
        None => None,
    };
    let pid = args
        .opt("pid")
        .map(|raw| {
            raw.parse::<u32>()
                .map_err(|_| CliError(format!("invalid --pid `{raw}`")))
        })
        .transpose()?;
    let cfg = sace_server::upgrade::UpgradeConfig {
        from,
        binary,
        data_dir,
        doctor,
        restart,
        stop_command,
        pid,
        stop_timeout: Duration::from_millis(args.parsed("stop-timeout-ms", 20_000)?),
        start_timeout: Duration::from_millis(args.parsed("start-timeout-ms", 60_000)?),
        stop_stale_proxies: args.flag("stop-stale-proxies"),
        force: args.flag("force"),
        now_ms: sace_server::upgrade::wall_clock_ms,
    };
    let report = sace_server::upgrade::run_upgrade(cfg).await;
    if args.flag("json") {
        print_json(&report.to_json())?;
    } else {
        print!("{}", report.render_text());
    }
    Ok(if report.upgraded {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

/// `doctor --runtime` (issue #141). Setup-time detection (`doctor` without `--runtime`) is
/// #38's `sace doctor`; this binary only implements the runtime half.
async fn cmd_doctor(raw: &[String]) -> Result<ExitCode, CliError> {
    let args = Args::parse(raw, &["runtime", "json", "no-run-tests"], DOCTOR_OPTS)?;
    let cfg = doctor_config(&args)?;
    let report = sace_server::doctor::run_runtime_checks(&cfg).await;
    if args.flag("json") {
        print_json(&report.to_json())?;
    } else {
        print!("{}", report.render_text());
    }
    Ok(if report.ok() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

fn doctor_config(args: &Args) -> Result<sace_server::doctor::DoctorConfig, CliError> {
    if !args.flag("runtime") {
        return err(
            "only `doctor --runtime` is implemented (setup-time checks are `sace doctor`, #38)",
        );
    }
    doctor_config_from(args)
}

/// The doctor settings shared by `doctor --runtime` and `upgrade`.
fn doctor_config_from(args: &Args) -> Result<sace_server::doctor::DoctorConfig, CliError> {
    use sace_server::git_client::{DEFAULT_REMOTE, DEFAULT_TARGET_REF, DEFAULT_TRACKING_REF};
    if args.flag("no-run-tests") && args.opt("test-command").is_some() {
        return err("--no-run-tests conflicts with --test-command");
    }
    let (proxy, repo) = git_common_args(args, "doctor / upgrade", 0)?;
    let min_role: Role = args.opt("min-role").unwrap_or("read").parse()?;
    let test_command = if args.flag("no-run-tests") {
        None
    } else {
        let program = args.opt("test-command").unwrap_or("git");
        let mut command = vec![program.to_string()];
        match args.opt("test-command") {
            Some(_) => command.extend(args.all("test-arg")),
            None if args.opt("test-arg").is_some() => {
                return err("--test-arg needs --test-command");
            }
            None => command.push("--version".to_string()),
        }
        Some(command)
    };
    let timeout_ms: u64 = args.parsed("timeout-ms", 30_000)?;
    if timeout_ms == 0 {
        return err("--timeout-ms must be greater than zero");
    }
    let run_tests_timeout_ms: u64 = args.parsed("run-tests-timeout-ms", 300_000)?;
    if run_tests_timeout_ms == 0 {
        return err("--run-tests-timeout-ms must be greater than zero");
    }
    Ok(sace_server::doctor::DoctorConfig {
        url: proxy.endpoint_url,
        repo,
        token: proxy.bearer_token,
        ca_pem: proxy.ca_pem,
        data_dir: args.opt("data-dir").map(PathBuf::from),
        min_role,
        target_ref: ref_arg(args, "target-ref", DEFAULT_TARGET_REF)?,
        tracking_ref: ref_arg(args, "tracking-ref", DEFAULT_TRACKING_REF)?,
        remote: ref_arg(args, "remote", DEFAULT_REMOTE)?,
        test_command,
        proxy_exe: std::env::current_exe()?,
        step_timeout: Duration::from_millis(timeout_ms),
        run_tests_timeout: Duration::from_millis(run_tests_timeout_ms),
    })
}

/// `--token`, else `$SACE_TOKEN` (keeps the secret out of `ps` and shell history).
fn bearer_token_arg(args: &Args) -> Result<String, CliError> {
    match args.opt("token") {
        Some(token) => Ok(token.to_string()),
        None => std::env::var("SACE_TOKEN")
            .or_else(|_| err("missing required --token (or set SACE_TOKEN)")),
    }
}

/// Registry mutations are persisted to disk; a running `serve` live-reloads `registry.json`.
const RESTART_NOTE_REPOS: &str = "sace-server: note: a running `serve` serves newly registered \
     repos on their first request (or at once via `POST /v1/admin/reload`)";

/// One maintenance pass ([`sace_server::maintenance_tick`]): lease reaping (durable rows AND
/// MCP engine txs) over every open repo handle, plus queue / tx gauges.
async fn reap_open_repos(state: &AppState) {
    let _report = sace_server::maintenance_tick(state).await;
}

/// The registry `serve` hosts: `--lease-ms` / `--workers` / `--test-slots` / queue depth flow
/// into every repo.
fn open_serve_registry(config: &ServerConfig) -> Result<RepoRegistry, CliError> {
    let mut registry_config = RegistryConfig::new(&config.data_dir);
    registry_config.default_lease_ms = config.default_lease_ms;
    registry_config.compiler.max_workers = config.compiler_workers_per_repo;
    registry_config.adapter_idle_secs = config.adapter_idle_secs;
    registry_config.compiler.max_queue_depth = config.max_compile_queue;
    registry_config.two_phase_max_symbols = config.two_phase_max_symbols;
    registry_config.tx_warn_threshold = config.tx_warn_threshold;
    registry_config.test_slots_per_repo = config.test_slots_per_repo;
    // ONE lane scheduler (issue #101) shared by every repo: `--memory-budget-mb` or the
    // auto-detected budget, one exclusive `Compile` slot per compiler worker.
    let budget_mb = config
        .memory_budget_mb
        .unwrap_or_else(sace_server::pressure::detect_static_budget_mb);
    registry_config.scheduler = Arc::new(sace_server::scheduler::LaneScheduler::new(
        budget_mb,
        config.compiler_workers_per_repo,
    ));
    registry_config.group_commit_window_ms = config.group_commit_window_ms;
    registry_config.group_commit_max_batch = config.group_commit_max_batch;
    registry_config
        .remote_workers
        .clone_from(&config.remote_workers);
    // Repos registered or extended over REST pin their stdio adapters too (#139).
    registry_config.pin_adapters = true;
    // `serve` opts its repos' `gc_sweep` in to reaping dead processes' scratch dirs (#231).
    registry_config.scratch_gc = Some(sace_mcp::scratch_gc::ScratchGcConfig::new(
        std::env::temp_dir(),
    ));
    Ok(RepoRegistry::open(
        registry_config,
        Arc::new(sace_mcp::SystemClock),
    )?)
}

#[cfg(test)]
mod tests {
    use super::{Args, cmd_repo, open_serve_registry, serve_config};
    use sace_engine::ObjectStore;
    use sace_model::{Container, Contract, Snapshot, SymbolVersion};
    use sace_server::registry::RepoRegistry;
    use std::collections::BTreeSet;

    const SCHEMA: &str = "CREATE TABLE users (\n  id INT PRIMARY KEY\n);\n\nCREATE TABLE orders (\n  id INT PRIMARY KEY,\n  user_id INT REFERENCES users(id)\n);\n";

    /// `db/schema.sql` tracked as ONE opaque `text` document (the Day 0 shape).
    fn day0_snapshot() -> Snapshot {
        let (cid, sid) = ("ctr_text_db_schema_sql", "sym_text_db_schema_sql__document");
        let mut ctr = Container::new(cid, "text", "file", "db/schema.sql", true);
        ctr.members.push(sid.to_string());
        ctr.rehash();
        let mut sv = SymbolVersion {
            symbol_id: sid.into(),
            alive: true,
            language: "text".into(),
            kind: "document".into(),
            display_name: "db/schema.sql".into(),
            namespace: "db/schema.sql".into(),
            container_id: cid.into(),
            parent_id: None,
            visibility: "public".into(),
            body: SCHEMA.into(),
            doc: String::new(),
            contract: Contract::new("text", ""),
            refs: BTreeSet::new(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        let mut snap = Snapshot::default();
        snap.containers.insert(cid.into(), ctr);
        snap.symbols.insert(sid.into(), sv);
        snap.compute_id();
        snap
    }

    fn passthrough_spec() -> (String, Vec<String>) {
        let script = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/passthrough_adapter.py");
        let python = if cfg!(windows) { "python" } else { "python3" };
        (
            "text".into(),
            vec![python.into(), script.display().to_string()],
        )
    }

    fn repo_cli(raw: &[&str]) -> Result<(), super::CliError> {
        let raw: Vec<String> = raw.iter().map(ToString::to_string).collect();
        cmd_repo(&raw)
    }

    #[test]
    fn repo_add_adapter_cli_validates_then_promotes_and_persists() {
        let dir = std::env::temp_dir().join(format!("sace-cli-add-adapter-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let data = dir.display().to_string();
        {
            let reg = RepoRegistry::open_at(&dir).unwrap();
            reg.import_snapshot(
                reg.new_entry("live", None, vec![passthrough_spec()])
                    .unwrap(),
                "seed",
                day0_snapshot(),
            )
            .unwrap();
        }
        let base = || {
            let reg = RepoRegistry::open_at(&dir).unwrap();
            let entry = reg.get_entry("live").unwrap();
            let store = sace_store_sqlite::SqliteStore::open(&entry.db_path, 4).unwrap();
            (entry.adapters, store.get_ref("main").unwrap())
        };
        let before = base();
        for bad in [
            vec!["add-adapter", "--data-dir", &data, "--id", "live"],
            vec![
                "add-adapter",
                "--data-dir",
                &data,
                "--id",
                "live",
                "--adapter",
                "sql",
            ],
            vec![
                "add-adapter",
                "--data-dir",
                &data,
                "--id",
                "live",
                "--adapter",
                "lua=builtin",
            ],
            vec![
                "add-adapter",
                "--data-dir",
                &data,
                "--id",
                "nope",
                "--adapter",
                "sql=builtin",
            ],
            vec![
                "add-adapter",
                "--data-dir",
                &data,
                "--id",
                "live",
                "--adapter",
                "text=builtin-x",
            ],
            vec![
                "add-adapter",
                "--data-dir",
                &data,
                "--id",
                "live",
                "--adapter",
                "sql=builtin",
                "--promote",
                "--no-promote",
            ],
            vec![
                "add-adapter",
                "--data-dir",
                &data,
                "--id",
                "live",
                "--adapter",
                "sql=builtin",
                "--import",
            ],
            vec!["register", "--data-dir", &data, "--id", "x", "--no-promote"],
            vec![
                "register",
                "--data-dir",
                &data,
                "--id",
                "x",
                "--adapter",
                "sql=builtin",
                "--adapter",
                "sql=builtin",
            ],
        ] {
            assert!(repo_cli(&bad).is_err(), "{bad:?} must be refused");
        }
        assert_eq!(base(), before, "refusals mutate nothing");

        repo_cli(&[
            "add-adapter",
            "--data-dir",
            &data,
            "--id",
            "live",
            "--adapter",
            "sql=builtin",
            "--agent",
            "cli-ops",
        ])
        .unwrap();
        let (adapters, head) = base();
        assert_ne!(head, before.1, "one promotion commit landed");
        assert_eq!(adapters.len(), 2);
        assert_eq!(
            adapters[1],
            ("sql".to_string(), vec!["builtin".to_string()])
        );
        let reg = RepoRegistry::open_at(&dir).unwrap();
        let entry = reg.get_entry("live").unwrap();
        let store = sace_store_sqlite::SqliteStore::open(&entry.db_path, 4).unwrap();
        let commit = store.get_commit(&head).unwrap();
        assert_eq!(commit.agent_id, "cli-ops");
        let snap = store.get_snapshot(&commit.snapshot_id).unwrap();
        assert!(
            snap.containers
                .values()
                .any(|c| c.path_meta == "db/schema.sql" && c.language == "sql")
        );
        // `--no-promote` registers without touching `main`.
        repo_cli(&[
            "add-adapter",
            "--data-dir",
            &data,
            "--id",
            "live",
            "--adapter",
            "css=builtin",
            "--no-promote",
        ])
        .unwrap();
        assert_eq!(base().1, head);
        assert_eq!(base().0.len(), 3);
        drop((store, reg));
        let _ = std::fs::remove_dir_all(&dir);
    }
    #[test]
    fn repo_register_pins_by_default_and_repo_pin_promotes_a_rebuilt_adapter() {
        let dir = std::env::temp_dir().join(format!("sace-cli-pin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let checkout = dir.join("checkout");
        std::fs::create_dir_all(&checkout).unwrap();
        let script = checkout.join("passthrough_adapter.py");
        let (_, fixture) = passthrough_spec();
        std::fs::copy(&fixture[1], &script).unwrap();
        let data = dir.join("data").display().to_string();
        let python = &fixture[0];
        let spec = format!("text={python},{}", script.display());
        let other = format!("notes={python},{}", script.display());

        repo_cli(&[
            "register",
            "--data-dir",
            &data,
            "--id",
            "pinned",
            "--adapter",
            &spec,
        ])
        .unwrap();
        repo_cli(&[
            "register",
            "--data-dir",
            &data,
            "--id",
            "raw",
            "--adapter",
            &other,
            "--no-pin",
        ])
        .unwrap();
        let reg = RepoRegistry::open_at(dir.join("data")).unwrap();
        let pinned = reg.get_entry("pinned").unwrap();
        let hash = pinned.pins["text"].hash.clone();
        assert_ne!(pinned.adapters[0].1[1], script.display().to_string());
        let raw = reg.get_entry("raw").unwrap();
        assert!(raw.pins.is_empty());
        assert_eq!(raw.adapters[0].1[1], script.display().to_string());
        drop(reg);

        repo_cli(&["show", "--data-dir", &data, "--id", "pinned"]).unwrap();
        for bad in [
            vec!["show", "--data-dir", &data, "--id", "nope"],
            vec!["pin", "--data-dir", &data, "--id", "pinned", "--no-pin"],
            vec!["list", "--data-dir", &data, "--language", "text"],
            vec![
                "pin",
                "--data-dir",
                &data,
                "--id",
                "pinned",
                "--language",
                "go",
            ],
        ] {
            assert!(repo_cli(&bad).is_err(), "{bad:?} must be refused");
        }

        std::fs::write(
            &script,
            std::fs::read_to_string(&fixture[1]).unwrap() + "\n# rebuilt\n",
        )
        .unwrap();
        let unchanged = RepoRegistry::open_at(dir.join("data")).unwrap();
        assert_eq!(
            unchanged.get_entry("pinned").unwrap().pins["text"].hash,
            hash
        );
        drop(unchanged);
        repo_cli(&[
            "pin",
            "--data-dir",
            &data,
            "--id",
            "pinned",
            "--language",
            "text",
        ])
        .unwrap();
        repo_cli(&["pin", "--data-dir", &data, "--id", "raw"]).unwrap();
        let reg = RepoRegistry::open_at(dir.join("data")).unwrap();
        assert_ne!(reg.get_entry("pinned").unwrap().pins["text"].hash, hash);
        assert!(reg.get_entry("raw").unwrap().pins.contains_key("notes"));
        drop(reg);
        let _ = std::fs::remove_dir_all(&dir);
    }

    use sace_server::{
        ServerConfig, compiler_workers_for_cores, default_compiler_workers, default_test_slots,
        test_slots_for_cores,
    };

    fn serve_args(raw: &[&str]) -> Args {
        let raw: Vec<String> = raw.iter().map(ToString::to_string).collect();
        Args::parse(
            &raw,
            &["insecure-http"],
            &["lease-ms", "workers", "test-slots"],
        )
        .unwrap()
    }

    #[test]
    fn compiler_workers_scale_with_cores_within_bounds() {
        for (cores, workers) in [
            (0, 4),
            (1, 4),
            (2, 4),
            (8, 4),
            (9, 4),
            (10, 5),
            (16, 8),
            (24, 12),
            (32, 16),
            (64, 16),
            (512, 16),
        ] {
            assert_eq!(compiler_workers_for_cores(cores), workers, "{cores} cores");
        }
        let host = default_compiler_workers();
        assert!((4..=16).contains(&host), "{host}");
        assert_eq!(ServerConfig::default().compiler_workers_per_repo, host);
    }

    #[test]
    fn workers_flag_overrides_the_host_default_verbatim() {
        let auto = serve_config(&serve_args(&["--insecure-http"])).unwrap();
        assert_eq!(auto.compiler_workers_per_repo, default_compiler_workers());
        for n in ["1", "3", "64"] {
            let config = serve_config(&serve_args(&["--workers", n])).unwrap();
            assert_eq!(config.compiler_workers_per_repo.to_string(), n);
        }
        let inline = serve_config(&serve_args(&["--workers=7"])).unwrap();
        assert_eq!(inline.compiler_workers_per_repo, 7);
        assert!(serve_config(&serve_args(&["--workers", "0"])).is_err());
        assert!(serve_config(&serve_args(&["--workers", "many"])).is_err());
    }

    #[test]
    fn test_slots_scale_with_cores_within_bounds() {
        for (cores, slots) in [
            (0, 2),
            (1, 2),
            (4, 2),
            (8, 2),
            (11, 2),
            (12, 3),
            (16, 4),
            (64, 4),
        ] {
            assert_eq!(test_slots_for_cores(cores), slots, "{cores} cores");
        }
        let host = default_test_slots();
        assert!((2..=4).contains(&host), "{host}");
        assert_eq!(ServerConfig::default().test_slots_per_repo, host);
    }

    #[test]
    fn test_slots_flag_overrides_the_host_default_and_reaches_the_registry() {
        let auto = serve_config(&serve_args(&["--insecure-http"])).unwrap();
        assert_eq!(auto.test_slots_per_repo, default_test_slots());
        for n in ["1", "3", "16"] {
            let config = serve_config(&serve_args(&["--test-slots", n])).unwrap();
            assert_eq!(config.test_slots_per_repo.to_string(), n);
        }
        let inline = serve_config(&serve_args(&["--test-slots=5"])).unwrap();
        assert_eq!(inline.test_slots_per_repo, 5);
        assert!(serve_config(&serve_args(&["--test-slots", "0"])).is_err());
        assert!(serve_config(&serve_args(&["--test-slots", "-1"])).is_err());
        assert!(serve_config(&serve_args(&["--test-slots", "many"])).is_err());

        let dir = std::env::temp_dir().join(format!("sace-test-slots-cli-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut config = serve_config(&serve_args(&["--test-slots", "3"])).unwrap();
        config.data_dir.clone_from(&dir);
        let registry = open_serve_registry(&config).unwrap();
        assert_eq!(registry.config().test_slots_per_repo, 3);
        drop(registry);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod git_cli_tests {
    use super::{Args, GIT_PULL_OPTS, GIT_STATUS_OPTS, git_pull_args, git_status_args};

    fn parse(raw: &[&str], flags: &[&str], opts: &[&str]) -> Args {
        let raw: Vec<String> = raw.iter().map(ToString::to_string).collect();
        Args::parse(&raw, flags, opts).unwrap()
    }

    #[test]
    fn git_status_args_apply_defaults_and_accept_inline_values() {
        let args = parse(
            &[
                "--url=https://h:8443",
                "--repo",
                "sace",
                "--token=t0k",
                "--ca",
                "/ca.pem",
            ],
            &[],
            GIT_STATUS_OPTS,
        );
        let (cfg, request) = git_status_args(&args).unwrap();
        assert_eq!(cfg.endpoint_url, "https://h:8443");
        assert_eq!(cfg.bearer_token, "t0k");
        assert_eq!(cfg.ca_pem.as_deref(), Some(std::path::Path::new("/ca.pem")));
        assert_eq!(cfg.max_retries, 3);
        assert_eq!(request.repo, "sace");
        assert_eq!(request.target_ref, "main");
        assert_eq!(
            request.tracking_ref, None,
            "left to the server ([bridges.git])"
        );

        let args = parse(
            &[
                "--url",
                "http://h",
                "--repo=r",
                "--token",
                "t",
                "--target-ref=dev",
                "--tracking-ref",
                "up-dev",
            ],
            &[],
            GIT_STATUS_OPTS,
        );
        let (_, request) = git_status_args(&args).unwrap();
        assert_eq!(
            (request.target_ref.as_str(), request.tracking_ref.as_deref()),
            ("dev", Some("up-dev"))
        );
    }

    #[test]
    fn git_pull_args_carry_every_option_and_no_fetch() {
        let base = ["--url", "http://h:1", "--repo", "r", "--token", "t"];
        let (cfg, request) = git_pull_args(&parse(&base, &["no-fetch"], GIT_PULL_OPTS)).unwrap();
        assert_eq!(cfg.max_retries, 0, "a pull is never retried unless asked");
        // Omitted names are left to the server ([bridges.git], else its built-in defaults).
        assert_eq!(request.remote, None);
        assert_eq!(request.branch, None);
        assert_eq!(request.tracking_ref, None);
        assert_eq!(request.target_ref, "main");
        assert_eq!(request.from, None);
        assert!(request.fetch);

        let mut raw = base.to_vec();
        raw.extend([
            "--no-fetch",
            "--from=abc123",
            "--remote",
            "upstream",
            "--branch=trunk",
            "--tracking-ref",
            "upstream-trunk",
            "--target-ref=dev",
            "--max-retries",
            "2",
        ]);
        let (cfg, request) = git_pull_args(&parse(&raw, &["no-fetch"], GIT_PULL_OPTS)).unwrap();
        assert_eq!(cfg.max_retries, 2);
        assert_eq!(request.from.as_deref(), Some("abc123"));
        assert_eq!(request.remote.as_deref(), Some("upstream"));
        assert_eq!(request.branch.as_deref(), Some("trunk"));
        assert_eq!(request.tracking_ref.as_deref(), Some("upstream-trunk"));
        assert_eq!(request.target_ref, "dev");
        assert!(!request.fetch);
    }

    #[test]
    fn git_args_fail_closed() {
        let status_err = |raw: &[&str]| {
            git_status_args(&parse(raw, &[], GIT_STATUS_OPTS))
                .unwrap_err()
                .to_string()
        };
        let pull_err = |raw: &[&str]| {
            git_pull_args(&parse(raw, &["no-fetch"], GIT_PULL_OPTS))
                .unwrap_err()
                .to_string()
        };
        assert!(status_err(&["--repo", "r", "--token", "t"]).contains("--url"));
        assert!(status_err(&["--url", "http://h", "--token", "t"]).contains("--repo"));
        assert!(status_err(&["--url", "ftp://h", "--repo", "r", "--token", "t"]).contains("http"));
        assert!(status_err(&["--url", "http://h", "--repo=", "--token", "t"]).contains("--repo"));
        assert!(
            status_err(&[
                "--url",
                "http://h",
                "--repo",
                "r",
                "--token",
                "t",
                "--target-ref="
            ])
            .contains("--target-ref")
        );
        assert!(
            status_err(&["--url", "http://h", "--repo", "r", "--token", "t", "extra"])
                .contains("extra")
        );
        assert!(
            status_err(&[
                "--url",
                "http://h",
                "--repo",
                "r",
                "--token",
                "t",
                "--max-retries",
                "x"
            ])
            .contains("--max-retries")
        );
        assert!(
            pull_err(&[
                "--url", "http://h", "--repo", "r", "--token", "t", "--from="
            ])
            .contains("--from")
        );
        assert!(
            pull_err(&[
                "--url", "http://h", "--repo", "r", "--token", "t", "--branch", " "
            ])
            .contains("--branch")
        );

        let raw = |v: &[&str]| v.iter().map(ToString::to_string).collect::<Vec<_>>();
        assert!(Args::parse(&raw(&["--bogus", "x"]), &["no-fetch"], GIT_PULL_OPTS).is_err());
        assert!(Args::parse(&raw(&["--no-fetch=1"]), &["no-fetch"], GIT_PULL_OPTS).is_err());
        assert!(Args::parse(&raw(&["--no-fetch"]), &[], GIT_STATUS_OPTS).is_err());
        assert!(Args::parse(&raw(&["--url"]), &[], GIT_STATUS_OPTS).is_err());
    }
}

#[cfg(test)]
mod blob_store_cli_tests {
    use super::{
        Args, BLOB_STORE_OPTS, blob_store_config, blob_store_not_ready, describe_blob_store,
    };
    use sace_server::blob_store::{BlobError, BlobStoreConfig, S3Config};
    use std::collections::BTreeMap;
    use std::path::{Path, PathBuf};

    const SECRET: &str = "sup3r-s3cr3t-value";

    fn resolve(raw: &[&str], env: &[(&str, &str)]) -> Result<BlobStoreConfig, String> {
        let raw: Vec<String> = raw.iter().map(ToString::to_string).collect();
        let args = Args::parse(&raw, &["s3-create-bucket"], BLOB_STORE_OPTS).unwrap();
        let env: BTreeMap<String, String> = env
            .iter()
            .map(|(k, v)| ((*k).to_string(), (*v).to_string()))
            .collect();
        blob_store_config(&args, Path::new("/data"), &|var| env.get(var).cloned())
            .map_err(|e| e.to_string())
    }

    fn s3(raw: &[&str], env: &[(&str, &str)]) -> S3Config {
        match resolve(raw, env).unwrap() {
            BlobStoreConfig::S3(cfg) => Some(cfg),
            BlobStoreConfig::Local { .. } => None,
        }
        .unwrap()
    }

    fn local(raw: &[&str], env: &[(&str, &str)]) -> PathBuf {
        match resolve(raw, env).unwrap() {
            BlobStoreConfig::Local { root } => Some(root),
            BlobStoreConfig::S3(_) => None,
        }
        .unwrap()
    }

    const S3_FLAGS: &[&str] = &[
        "--blob-store",
        "s3",
        "--s3-endpoint",
        "http://127.0.0.1:9100",
        "--s3-access-key",
        "rustfsadmin",
        "--s3-secret-key",
        SECRET,
    ];

    #[test]
    fn defaults_to_local_disk_under_the_data_dir() {
        assert_eq!(
            resolve(&[], &[]).unwrap(),
            BlobStoreConfig::Local {
                root: PathBuf::from("/data/blobs")
            }
        );
        assert_eq!(
            resolve(&[], &[("SACE_BLOB_STORE", "  ")]).unwrap(),
            BlobStoreConfig::default_local(Path::new("/data"))
        );
    }

    #[test]
    fn blob_dir_flag_wins_over_env_which_wins_over_default() {
        assert_eq!(
            local(&[], &[("SACE_BLOB_DIR", "/env/blobs")]),
            PathBuf::from("/env/blobs")
        );
        assert_eq!(
            local(
                &["--blob-dir", "/flag/blobs"],
                &[("SACE_BLOB_DIR", "/env/blobs")]
            ),
            PathBuf::from("/flag/blobs")
        );
        assert_eq!(
            local(&["--blob-store=LOCAL"], &[("SACE_BLOB_STORE", "s3")]),
            PathBuf::from("/data/blobs")
        );
    }

    #[test]
    fn s3_flags_fill_the_config_with_documented_defaults() {
        let cfg = s3(S3_FLAGS, &[]);
        assert_eq!(cfg.endpoint, "http://127.0.0.1:9100");
        assert_eq!(cfg.access_key, "rustfsadmin");
        assert_eq!(cfg.secret_key, SECRET);
        assert_eq!(cfg.bucket, "sace-blobs");
        assert_eq!(cfg.region, "us-east-1");
        assert_eq!(cfg.prefix, "");
        assert_eq!(cfg.public_endpoint, None);
        assert!(!cfg.create_bucket);

        let mut raw = S3_FLAGS.to_vec();
        raw.extend([
            "--s3-bucket",
            "assets",
            "--s3-region",
            "eu-west-1",
            "--s3-prefix",
            "team-a",
            "--s3-public-endpoint",
            "https://cdn.example.test",
            "--s3-create-bucket",
        ]);
        let cfg = s3(&raw, &[]);
        assert_eq!(cfg.bucket, "assets");
        assert_eq!(cfg.region, "eu-west-1");
        assert_eq!(cfg.prefix, "team-a");
        assert_eq!(
            cfg.public_endpoint.as_deref(),
            Some("https://cdn.example.test")
        );
        assert!(cfg.create_bucket);
    }

    #[test]
    fn s3_env_vars_back_every_flag_and_flags_win() {
        let env = [
            ("SACE_BLOB_STORE", "S3"),
            ("SACE_S3_ENDPOINT", "http://env:9000"),
            ("SACE_S3_PUBLIC_ENDPOINT", "http://public:9000"),
            ("SACE_S3_BUCKET", "env-bucket"),
            ("SACE_S3_REGION", "ap-south-1"),
            ("SACE_S3_ACCESS_KEY", "env-access"),
            ("SACE_S3_SECRET_KEY", "env-secret\n"),
            ("SACE_S3_PREFIX", "env-prefix"),
            ("SACE_S3_CREATE_BUCKET", "1"),
        ];
        let cfg = s3(&[], &env);
        assert_eq!(cfg.endpoint, "http://env:9000");
        assert_eq!(cfg.public_endpoint.as_deref(), Some("http://public:9000"));
        assert_eq!(cfg.bucket, "env-bucket");
        assert_eq!(cfg.region, "ap-south-1");
        assert_eq!(cfg.access_key, "env-access");
        assert_eq!(cfg.secret_key, "env-secret");
        assert_eq!(cfg.prefix, "env-prefix");
        assert!(cfg.create_bucket);

        let cfg = s3(S3_FLAGS, &env);
        assert_eq!(cfg.endpoint, "http://127.0.0.1:9100");
        assert_eq!(cfg.access_key, "rustfsadmin");
        assert_eq!(cfg.secret_key, SECRET);
        assert_eq!(cfg.bucket, "env-bucket");

        for (raw, want) in [
            ("true", true),
            ("TRUE", true),
            ("0", false),
            ("false", false),
        ] {
            let cfg = s3(S3_FLAGS, &[("SACE_S3_CREATE_BUCKET", raw)]);
            assert_eq!(cfg.create_bucket, want, "{raw}");
        }
        let bad = resolve(S3_FLAGS, &[("SACE_S3_CREATE_BUCKET", "maybe")]).unwrap_err();
        assert!(bad.contains("SACE_S3_CREATE_BUCKET"), "{bad}");
    }

    #[test]
    fn s3_without_endpoint_or_credentials_is_refused_by_name() {
        let none = resolve(&["--blob-store", "s3"], &[]).unwrap_err();
        for flag in ["--s3-endpoint", "--s3-access-key", "--s3-secret-key"] {
            assert!(none.contains(flag), "{none}");
        }
        let no_secret = resolve(
            &[
                "--blob-store",
                "s3",
                "--s3-endpoint",
                "http://127.0.0.1:9100",
                "--s3-access-key",
                "rustfsadmin",
            ],
            &[],
        )
        .unwrap_err();
        assert!(no_secret.contains("--s3-secret-key"), "{no_secret}");
        assert!(!no_secret.contains("--s3-endpoint"), "{no_secret}");
        assert!(!no_secret.contains("--s3-access-key"), "{no_secret}");
        let no_endpoint = resolve(
            &[
                "--blob-store",
                "s3",
                "--s3-access-key",
                "rustfsadmin",
                "--s3-secret-key",
                SECRET,
            ],
            &[],
        )
        .unwrap_err();
        assert!(no_endpoint.contains("--s3-endpoint"), "{no_endpoint}");
        assert!(!no_endpoint.contains(SECRET), "{no_endpoint}");
    }

    #[test]
    fn unknown_backend_is_refused() {
        let e = resolve(&["--blob-store", "gcs"], &[]).unwrap_err();
        assert!(e.contains("`local` or `s3`"), "{e}");
        assert!(resolve(&[], &[("SACE_BLOB_STORE", "ftp")]).is_err());
    }

    #[test]
    fn startup_log_and_errors_never_leak_the_secret_key() {
        let mut raw = S3_FLAGS.to_vec();
        raw.extend(["--s3-prefix", "team-a", "--s3-create-bucket"]);
        let cfg = resolve(&raw, &[]).unwrap();
        let line = describe_blob_store(&cfg);
        assert_eq!(
            line,
            "s3 (endpoint http://127.0.0.1:9100, bucket sace-blobs, region us-east-1, prefix team-a, create-bucket)"
        );
        let error = blob_store_not_ready(
            &cfg,
            &BlobError::S3 {
                status: 403,
                message: "InvalidAccessKeyId".into(),
            },
        )
        .to_string();
        assert!(error.contains("--s3-create-bucket"), "{error}");
        assert!(error.contains("HTTP 403"), "{error}");
        for text in [line, error, format!("{cfg:?}")] {
            assert!(!text.contains(SECRET), "secret leaked: {text}");
        }
        let local = BlobStoreConfig::default_local(Path::new("/data"));
        assert_eq!(describe_blob_store(&local), "local (dir /data/blobs)");
        assert!(
            blob_store_not_ready(&local, &BlobError::Io("denied".into()))
                .to_string()
                .contains("--blob-dir")
        );
    }
}

async fn managed_shutdown() {
    if let Some(path) = std::env::var_os("SACE_MANAGED_STOP") {
        let stop = PathBuf::from(path);
        while !stop.is_file() {
            tokio::time::sleep(Duration::from_millis(100)).await;
        }
    } else {
        std::future::pending::<()>().await;
    }
}
