# Changelog

All notable changes to SACE are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and SACE follows [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- **Unified `sace` CLI** (`sace up`, `share`, `join`, `connect`, `pr`, `diff`, `doctor`, `status`, `stats`, `down`, `service`, `server`) with live repo onboarding, background `origin/main` auto-sync, pinned-TLS Ed25519 sharing, and per-project MCP + no-worktree agent configuration.
- **Embedded live status & diff UI** served at `/` and `/ui` with strict SHA-256 CSP, dark/light mode, DB health, load metrics, repo sync state, live SSE feed, and clickable commit-diff drawers.
- **Symbol-grouped diffs** via `sace diff`, `diff_refs` MCP, and `GET /v1/repos/{repo}/diff` (omitting rank-only shifts and flagging `[CONTRACT CHANGED]`).
- **1-step & stacked GitHub PR export** via `sace pr`, `export_pr` MCP, and `POST /v1/repos/{repo}/git/pr` with `--commits`, `--agent`, and `--stack` dependency closure.
- **Lean 4 language adapter** (`adapters/lean/`) with byte-exact projection over all 30 SACE Lean 4 proofs, Lake checking, and `sorry` rejection.
- **Fast Rust & Windows parity:** snapshot-only `Cargo.toml` / new-crate validation with incremental mirrors, multi-workspace monorepo support with `[workspace.lints]` and `[patch]`, cross-crate workspace dependency edges, transitive `rustc-direct` replay, Windows path & CRLF surgical export parity, grouped `use` blank-line preservation, and prebuilt build-artifact pass-through in `run_tests` sandboxes.
- **Lean MCP agent loop:** one-shot `apply_edits` with MVCC read-set guard, batch discovery (`grep_graph`, `search_symbols`, `read_container`), `read_neighborhood`, `--tool-profile graph`, default `core` MCP profile, slim staging receipts (`include_refs` opt-in), and default `text=builtin:**` catch-all passthrough.
- **Impacted test runs:** `sace impacted-tests [--base <ref>] [--suite <name>] [--json] [--run]` narrows every `sace.toml` suite to the tests SACE's cached symbol graph (`.sace/impact.db`) says the branch's changes reach, failing closed per suite; `cargo xtask test [--fast | --impacted | --bench | --full]`; a first-class `cargo nextest run` runner (`-E` anchored filterset plus `-p` owning packages); SACE's own `sace.toml` suites; a `bench` nextest profile (the local default profile skips the multi-minute benchmarks, CI still runs every test); and `cargo xtask ci` runs nextest (plus doctests) when installed.
- **Cross-crate impact selection & fast incremental Rust import:** a `pub` item of a library crate no longer forces a full run by itself — callers in dependent workspace crates are followed through the Rust adapter's resolved cross-crate edges, and the walk still fails closed on graphs without workspace resolution, cross-crate glob imports, visited traits / trait impls / macros of a depended-upon crate, unvisited `.method(` calls of visited `pub` methods, and `<crate>::…` paths or imports the graph left unresolved. `import_files` of the Rust adapter parses files in parallel and resolves refs only for the requested files (byte-identical to the restricted full import; ~3.3 s → ~0.4 s for a one-file sync of this repo).
- **Operations & observability:** `sace service` (launchd / systemd / Windows Task Scheduler), non-root `Dockerfile`, stdio adapter bundle pinning (`repo pin`), `doctor --runtime` health check, and automatic local metadata-only agent workflow telemetry with offline `sace stats`.

### Security
- **Git option injection closed (#234):** remotes, branch names and revisions reach `git` only as validated `GitRemote` / `GitRefName` / `GitRev` values, `rev-parse` runs after `--end-of-options`, an option-like `pull_from_git` `from` (`--all`, `-q`, `--git-dir=...`) is refused, and an MCP server without a registered `repo_root` refuses `pull_from_git` instead of pulling into any host path.
- **S3 TLS trust (#244):** `https://` S3 endpoints read the OS trust store in process through `rustls-native-certs` (macOS keychain trust settings honored, so *Never Trust* roots stay untrusted) instead of shelling out to `/usr/bin/security` or PowerShell.

### Removed
- **Legacy Base64 JSON upload:** `POST /v1/repos/upload` (single-shot and `chunk_index` chunked Base64 bodies, 140 MiB request limit) is gone; folder uploads use only the content-addressed raw binary streaming API (`POST /v1/repos/uploads`, `PUT .../files`, `POST .../complete`, see `docs/BLOB_STORAGE.md`). `upload` stays a reserved repository id.

### Fixed
- **Atomic Git sync (#246):** `sync_from_git` lands its commit, ref CAS, Git SHA mapping and tracking cursor in one `SqliteStore` transaction (`ObjectStore::commit_git_sync`); the un-collected `\0sace.git-sync:` recovery rows are no longer written and are retired when a database is opened.
- **Bounded subprocesses (#236, #237):** `sace-host::wait_bounded` measures its deadline on the monotonic clock, and the Git bridge and Lean adapter kill a timed-out child's whole process tree.
- **Configured Git target in the dashboard (#193, #194):** `/v1/status` `git_sync` reports the resolved `[bridges.git]` `remote`, `branch` and `tracking_ref` (one shared strict resolver), and the graph's Git row uses them instead of a hard-coded `origin-main`.
