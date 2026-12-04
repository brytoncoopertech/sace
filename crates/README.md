# Rust Workspace (`crates/`)

The Rust workspace implements Layer 1 of SACE: deterministic storage, concurrency control, N-way merging, MCP tool dispatch, and simulation testing. All core maps and sets use `BTreeMap` and `BTreeSet` for deterministic hashing and replay.

## Crates

The dependency DAG and the invariants it enforces are in [`docs/CRATE_ARCHITECTURE.md`](../docs/CRATE_ARCHITECTURE.md).

| Crate | Purpose |
|---|---|
| `crates/sace-model` | Pure, zero-I/O data model: symbols, containers, snapshots, commits, contracts, edges, and byte-stable `content_hash` |
| `crates/sace-engine` | Pure deterministic state machine: `ObjectStore` trait + `MemoryStore`, `LanguageAdapter` trait, `Clock`, handle-only `CommitEngine` + `rebase_tx`, N-way `MergeEngine`, `WarningCursor`, and pure PR slicing (`slice`) |
| `crates/sace-store-sqlite` | `SqliteStore` (WAL, O(k) deltas, zstd blobs, FTS5 trigram, reverse edges, delta-safe GC). The only `rusqlite`/`zstd` user. |
| `crates/sace-adapter-stdio` | `StdioAdapter` JSON-RPC client with closure slicing. The only crate that spawns adapter sidecars. |
| `crates/sace-adapter-rs` | The Rust `LanguageAdapter` (`syn` parsing, `cargo`/`rustc`/`rust-analyzer` validation, module moves), run in process by `sace-server` (`rust=builtin`) and wrapped by the `adapters/rs` stdio sidecar. Its AST side never waits for a running `cargo check`. |
| `crates/sace-git` | Surgical `export_git`, stacked-branch materialization for `slice_pr`, and incremental `sync_from_git`. The only crate that runs `git`. |
| `crates/sace-host` | Std-only host portability helpers for every crate that starts an external tool: `plain_path` (no verbatim `\\?\` path reaches a child), `link_any` (symlink, else a Windows junction or copy), `resolve_program` (a project's `node_modules/.bin` / `.venv` tools, then `PATH`, through `PATHEXT`) and `spawn_bounded` (deadline plus process-tree kill). Never a dependency of `sace-model` or `sace-engine`. |
| `crates/sace-mcp` | Local stdio MCP JSON-RPC 2.0 server (`sace-mcp` binary) exposing 27 symbol, authoring, transaction, test, merge, export, and GC tools, plus the sandboxed `run_tests` runner (`test_runner`) |
| `crates/sace-sim` | Seeded `SplitMix64` deterministic simulation runner, `MockAdapter`, and the single consolidated integration-test binary (`tests/it/`): DST, `proptest`, SQLite memory/GC, `tsgo`/Python/Git E2E, swarm |

## Running `sace-mcp`

```bash
cargo run --release -p sace-mcp -- \
  --db ./repo.sace.db \
  --adapter-cmd node \
  --adapter-arg adapters/ts/dist/index.js \
  --import ./path/to/repo \
  --cache-cap 32
```

### CLI Options
- `--db <path>`: SQLite WAL file path (default `sace.db`).
- `--adapter-cmd <bin>`: Language adapter executable (default `node`).
- `--adapter-arg <arg>`: Repeatable argument passed to the adapter.
- `--import <dir>`: One-time import when the database has no `main` ref. Skipped on restart once `main` exists.
- `--repo-root <dir>`: Source repository root for external `tsconfig.json` and `node_modules` resolution, and the (never mutated) scaffolding source for `run_tests` scratch workspaces (defaults to `--import`).
- `--cache-cap <n>`: Bounded LRU snapshot cache size for small repos (default `32`).
- `--language <name>`: Adapter language label (default `typescript`).

### Exposed MCP Tools (27)
- **Read:** `head`, `list_containers`, `search_symbols`, `grep_graph`, `read_symbol`, `read_container`, `callers`
- **Transactions:** `begin_tx`, `write_symbol`, `replace_in_symbol`, `rename_symbol`, `move_symbol`, `delete_symbol`, `rebase_tx`, `commit`, `abort`
- **Authoring:** `create_container`, `delete_container`, `update_container_imports`, `create_symbol`
- **Testing:** `run_tests` (real test command, no shell, against an open staged tx or a committed ref)
- **Merge, Export, Git, GC:** `preview_merge`, `merge_branches`, `export_git`, `slice_pr`, `sync_from_git`, `gc_sweep`

#### Authoring and `run_tests`
- `create_container { tx_id, path, language?, kind?, ordering_sensitive?, external_imports?, container_id? }` stages a new file. Paths must be relative, without `..`, empty segments or NUL bytes.
- `create_symbol { tx_id, container_id | path, body, display_name?, kind?, namespace?, visibility?, symbol_id?, contract_surface? }` stages one new declaration. Missing metadata comes from the adapter's `parse_symbol`, and `refs` plus `contract` are re-extracted by `analyze_symbol`.
- `update_container_imports { tx_id, container_id | path, external_imports?, add?, remove? }` replaces the header lines, then removes, then adds, and re-validates every live member. `rebase_tx` 3-way merges a concurrent imports edit (`merged_containers`) and reports anything it cannot merge (`conflicting_containers`).
- Default container and symbol ids come from the adapter's own importer: the file is imported from a scratch dir with `import_files`. A later re-import of the exported file (`sync_from_git`) therefore yields the same ids, and untouched callers keep resolving.
- `delete_container { tx_id, container_id | path, cascade_symbols? }` fails with `ContainerNotEmpty` while live symbols remain. With `cascade_symbols` it tombstones them and returns advisory diagnostics for their callers.
- Phase 2 rejects: a live write into a container deleted on `HEAD` (`ContainerConflict`), a delete of a container that gained live symbols (`ContainerNotEmpty`), a concurrent create, edit or delete of the same container, or a duplicate path (`ContainerConflict`). A checked symbol whose container's `external_imports` changed on `HEAD` makes the transaction stale, so Phase 1 re-checks it against `HEAD`.
- `run_tests { command, args?, tx_id?, ref?, timeout_ms?, max_output_bytes? }` projects the staged tx (or the ref) into a temporary workspace that is always removed. It copies scaffolding from `--repo-root` and symlinks `node_modules`, `.venv` and `venv`. It skips `.git` and `target`, and leaves out files of deleted containers. It runs `command` with `args` and no shell, in its own process group. The timeout (`1000..=300000` ms, default `60000`) kills the whole group, and output is capped (`1024..=262144` bytes, default `65536`). `cargo` gets a scrubbed `CARGO_*` environment and a persistent per-repo `CARGO_TARGET_DIR`. A ref run holds a temporary GC pin for its snapshot. The result is `{ passed, exit_code, timed_out, duration_ms, snapshot_id, tx_id, stdout, stderr, truncated, workspace, files_projected, scaffold_files }`.

Every tool response includes piggybacked stale-contract warnings for the calling session.

## Testing

```bash
cargo xtask ci                     # fmt, clippy -D warnings, TS build, tests, Lean (see CONTRIBUTING.md)
cargo test --workspace             # tests only (needs adapters/ts/dist: cd adapters/ts && npm ci && npm run build)
cargo test -p sace-sim --test it   # just the consolidated integration binary
```
