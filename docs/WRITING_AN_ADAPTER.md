# Writing a SACE Language Adapter

Every language and file format in SACE plugs into the same `LanguageAdapter` trait (`crates/sace-engine/src/adapter.rs`). The core engine (`sace-model`, `sace-engine`, `sace-store-sqlite`, `sace-server`) stays 100% language-agnostic.

## Choosing Built-In Rust vs. Stdio Sidecar

| Adapter Style | When to Use | Reference Implementation |
|---|---|---|
| **Built-in pure-Rust crate** (`--adapter <lang>=builtin`) | Formats and languages with fast, self-contained Rust parsers (Markdown, CSS/SCSS/Less, HTML/SVG, JSON/TOML/YAML, TypeScript/JS via Oxc, Python via Ruff, SFC, SQL, HCL, Text; planned: GraphQL, Protocol Buffers, Prisma). Zero extra persistent processes, minimal RAM overhead. | `crates/sace-adapter-md/` |
| **Stdio JSON-RPC sidecar** (`--adapter <lang>=prog,arg...`) | Languages with an official compiler or parser in their own ecosystem (TypeScript/JS via `tsgo`, Rust via `rustc`/`rust-analyzer`, PHP via `nikic/php-parser`, Swift, Kotlin, Go, C#, Dart, Lean 4, Quint). | `adapters/rs/`, `adapters/ts/`, `adapters/php/`, `adapters/py/` |

## The Adapter Contract

Whether built-in or stdio JSON-RPC (one JSON line per request/reply over stdin/stdout, see `crates/sace-adapter-stdio/src/lib.rs`), an adapter implements:

1. **`import_repo` / `extract`:** Walk files cleanly (respecting `.gitignore` and skipping `node_modules`, `vendor`, `target`, `dist`, `.git`), split each file into a `Container` and addressable `SymbolVersion`s (`sym_ver: 0`), extract `doc` comments, and emit `DependencyEdge`s (`Calls`, `TypeRef`, `Implements`, `Imports`, `Unresolved`).
2. **`analyze_symbol`:** Given an overlay `Snapshot` and one edited `SymbolVersion`, re-extract its `refs`, canonical `Contract` (signature/type/exports excluding body), and `doc`.
3. **`validate_scoped`:** Given an overlay `Snapshot` and `to_check: BTreeSet<SymbolId>`, project the snapshot into an isolated mirror (never mutating `repo_root`), run the language's parser/typechecker, and return symbol-attributed `Diagnostic`s (exact `symbol_id` and 1-based line relative to the symbol). Fail closed on config or compiler crashes.
4. **`project_container`:** Deterministically render a `Container` and its live ordered `members` back into valid source text. Untouched symbols should round-trip byte-for-byte.
5. **`compute_derived_writes` & `impacted`:** Optional derived symbol updates and reverse-impact overrides (defaulting to edge-based impact).
6. **Optional enhancements:**
   - `rename_symbol_body`: token-aware identifier renaming (skips strings and comments).
   - `plan_move_containers`: atomic bulk file/namespace move plans (see `adapters/php/src/Mover.php`).
   - `parse_in_memory(path, content)`: parse ONE file held in memory into exactly the partial `Snapshot` (same ids, bodies, refs and `snapshot_id`) that `import_files` returns for a root holding only that file. `write_file` and `create_symbol` use it to derive importer ids without a scratch-directory round trip. The default reports `InMemoryParseError::RequiresDisk`, and callers then write a scratch root and call `import_files`; keep it only when the importer genuinely reads the checkout. External stdio sidecars answer it through the optional `parse_in_memory` protocol method (below); a sidecar without it keeps the `RequiresDisk` behavior. In-process adapters built on `sace_host::WorkspaceDiscovery` implement it with `WorkspaceDiscovery::load_in_memory`; add a test that compares it with `import_files` on a one-file scratch root.
7. **Source conventions (structured hooks, never engine greps):** `sace-engine` and `sace-mcp` know no language keywords, so each adapter answers for its own syntax. All default to "nothing":
   - `is_public(&SymbolVersion)`: whether a symbol is visible outside its module or package (drives informational `sibling_additions` / `branch_additions`). Use `sace_engine::visibility_is_one_of(&symbol.visibility, &[...])` with the exact values your importer emits (Rust: `pub` only, never `pub(crate)`).
   - `is_test(&SymbolVersion)`: test code by syntax (test attributes, test-framework calls, test names). Runner and file conventions (test directories, `*_test` files) are layered on top by callers; `deny_test_weakening` and the seam-signal detector use it.
   - `skipped_test_markers(&SymbolVersion)` (and the derived `has_skipped_test`): the number of test-disabling markers (`#[ignore]`, `.skip(`, `pytest.mark.skip`, `t.Skip(`, `@Disabled`, ...) in the body; `deny_test_weakening` rejects an edit that raises it. `sace_engine::count_markers` counts a marker list.
   - `test_probe_markers()`: body substrings every test of your languages contains one of; impact selection greps for them to decide whether a snapshot holds any test (an adapter reporting none makes impacted-only runs fail safe to the full suite).
   - Stdio sidecars do not answer these per symbol: `sace-adapter-stdio` serves them from its per-language table (`crates/sace-adapter-stdio/src/conventions.rs`). Add your sidecar's language there; an unknown language keeps the legacy shared vocabulary.
   - Wrapper adapters (routers, hot-swap slots, remote workers, overlays) must forward every hook, including the defaulted ones; a wrapper that forgets one silently drops the capability.
   - mtime-tracked manifest auto-refresh (`Cargo.toml`, `composer.json`, `tsconfig.json`, `Package.swift`, `go.mod`) so config changes apply without restarting `sace-server`.

## Required Test Bar for Every New Adapter

1. **Import & round-trip fidelity:** Import a real multi-file fixture, project every container, and verify valid syntax and byte-exact untouched files.
2. **Concurrent same-file edits:** Two transactions editing separate symbols in the same container both commit with 0 conflicts.
3. **Fail-closed validation:** Syntax errors, type errors, and breaking signature changes are rejected before commit with exact `symbol_id` and line numbers.
4. **Export & re-import:** `export_git` produces a clean compiling tree that re-imports with 0 diagnostics.
5. **Lifecycle hygiene (sidecars):** Exiting stdin EOF or SIGTERM cleans up temp mirrors and child processes without leaking zombies.

## Collaborator Playbook: Adding a New Language Adapter Without Split-Brain

The failure mode to avoid is **split-brain**: some of a repository's files live in the SACE graph while the language you are about to support lives only on disk (agents edit those files with plain file tools, SACE never sees the edits, and the first `export_git` silently loses or reverts them). The path below keeps every file inside SACE from the first day, lets you build the adapter at your own pace, and then upgrades live repositories in place with no restart and no history loss.

### Day 0: track the new language inside SACE as opaque documents

Register the repository with an opaque passthrough adapter for the files your language will own: every file becomes ONE container holding ONE `document` symbol whose body is the whole file, so projection is byte-exact by construction and agents edit those files through SACE transactions like everything else.

- The built-in `text=builtin:**` passthrough is enabled by default ([#128](https://github.com/sace-dev/sace/issues/128), [#3](https://github.com/sace-dev/sace/issues/3)); [`crates/sace-server/tests/fixtures/passthrough_adapter.py`](../crates/sace-server/tests/fixtures/passthrough_adapter.py) is a ~100-line stdio reference (one `document` symbol per file, empty diagnostics, byte-exact `project_container`).
- Edits to those files are whole-file edits (no symbol-level `callers` / `impact` yet), but nothing drifts between disk and the graph, and Git export stays lossless.

### Build the adapter

Pick built-in (pure-Rust crate under `crates/sace-adapter-<lang>/`, declared ONCE in the `CATALOG` of `crates/sace-mcp/src/adapter_catalog.rs` — language, detection extensions, project markers, `Wiring`, soundness, worker sharing, auxiliary files — which detection, spec validation, live promotion and the registry all read) or stdio sidecar (`adapters/<lang>/`). Either way:

1. **Protocol.** A stdio sidecar answers one JSON line per request on stdin (`{"id","method","params"}`) with one JSON line on stdout (`{"id","ok","result"|"error"}`); see `crates/sace-adapter-stdio/src/lib.rs`. The client sends `import_repo`, `import_files`, `project_container`, `validate_scoped`, `analyze_symbol`, `compute_derived_writes`, `classify_compat`, `impacted`, `parse_symbol`, `rename_symbol_body` and `plan_move_containers`. `classify_compat` must work from the first request: live promotion uses it as the sidecar's startup probe. Optional methods: `parse_in_memory` (`{"path","content"}` -> the partial `Snapshot` that `import_files` returns for a root holding only that file; `adapters/rs` implements it so `write_file` skips the scratch checkout), `validation_auxiliary_files` and `validation_referenced_paths`. A sidecar without an optional method answers `ok: false` with `unknown method: <name>` (or a JSON-RPC style `method not found` / `-32601`); the client remembers that and never asks again. Any other `parse_in_memory` failure falls back to the scratch-root `import_files`, which stays authoritative.
2. **Byte-exact projection.** `project_container` of an untouched container must reproduce the file byte for byte (comments, blank lines, trailing newline, CRLF). This is exactly what the promotion gate checks; a fidelity gap here blocks Day 1.
3. **Contracts and refs.** `analyze_symbol` returns the signature-level `Contract` (excluding the body) and every outgoing `DependencyEdge`; unknown targets are explicit `Unresolved` edges, never silently dropped. Emit neutral boundary keys (`http:`, `sql:table:`, `env:`, ...) for cross-language links (`crates/sace-engine/src/bridges.rs`).
4. **Scoped validation.** `validate_scoped` checks only `to_check` against an isolated mirror of the overlay snapshot and returns symbol-attributed diagnostics with 1-based lines; it fails closed on configuration or compiler crashes. Target snapshot-only validation (plus declared read-only inputs such as lockfiles and installed dependencies) rather than reading the live checkout; remaining checkout-config and mirror-isolation gaps in existing adapters are tracked in [#137](https://github.com/sace-dev/sace/issues/137).
5. **Impact and tests.** If the language has a test runner, wire affected-test narrowing in [`crates/sace-mcp/src/runner_port.rs`](../crates/sace-mcp/src/runner_port.rs) and [`crates/sace-mcp/src/runner_impact.rs`](../crates/sace-mcp/src/runner_impact.rs) (and override `impacted` on `LanguageAdapter` when edge-based impact is not enough).
6. **Fixtures and E2E.** Meet the [Required Test Bar](#required-test-bar-for-every-new-adapter) above with a real multi-file fixture, plus a `crates/sace-sim/tests/it/<lang>_adapter_e2e.rs` suite.
7. **Register the maintenance surface.** Add the adapter, its upstream parser/compiler and its regression suite to [`docs/MAINTENANCE_SURFACE.md`](./MAINTENANCE_SURFACE.md).

Before opening the PR, rehearse Day 1 locally: import a copy of a real repository with the Day 0 passthrough, then run `repo add-adapter` against it (below). A `422 promotion_failed` names the exact path and reason (diagnostic or first differing byte), which is the fastest fidelity test you have.

### Day 1: upgrade live repositories in place

Once the adapter is released, an operator registers it on each live repository. Every container whose path the new adapter claims (and that is still stored under another language, e.g. the Day 0 `text` documents) is promoted in place:

```bash
# Built-in adapter: any Admin token on the repo
curl -sS -X POST https://sace.example:8443/v1/repos/myrepo/adapters \
  -H "Authorization: Bearer $SACE_TOKEN" -H 'content-type: application/json' \
  -d '{"adapters":["sql=builtin"]}'

# Stdio sidecar, from the CLI on the server host (over REST this needs a `*` Admin token)
sace-server repo add-adapter --data-dir ~/.sace/data --id myrepo \
  --adapter 'go=["/opt/sace/bin/sace-adapter-go","--stdio"]' --agent ops
```

What the server guarantees (`crates/sace-server/src/promote.rs`, verified by `models/adapter_promotion.qnt` and `proofs/SACE/AdapterPromotion.lean`):

- **Byte-exact gate, fail-closed.** Candidate bytes are materialized from the SACE snapshot (never from the host checkout) into a private scratch dir, imported by the new adapter, validated with zero diagnostics, and re-projected; any spawn failure, import error, diagnostic or single differing byte is a `422 promotion_failed` with the path and reason, and neither `registry.json` nor `main` changes.
- **One MVCC commit.** The promotion lands as a single commit on `main` (opaque symbols tombstoned, AST symbols created, same paths and bytes). Open transactions on other files keep committing; a transaction that edited a promoted file before the promotion gets a standard conflict instead of overwriting the new AST.
- **Zero restart, zero history loss.** `registry.json` is updated atomically (owner-only temp file, fsync, rename, directory fsync) only after the commit landed, behind a write-ahead journal that a restart rolls forward or discards; the live repo handle's adapter routers are hot-swapped in place, so `search_symbols`, `callers` and symbol-level edits work in the same MCP session. All earlier commits stay in the log.

See [`docs/MCP_SETUP.md`](./MCP_SETUP.md#6-add-a-language-adapter-to-a-live-repository) for the full request / response schema, RBAC and error codes.
