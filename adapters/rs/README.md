# Rust Language Adapter (`adapters/rs/`)

Adapter #3 implements the same stdio JSON-RPC `LanguageAdapter` protocol as the TypeScript and Python adapters (`adapters/ts/src/protocol.ts`, `crates/sace-core/src/stdio_adapter.rs`), for Rust crates and workspaces. It runs on the unchanged `sace-core` engine and the unchanged `sace-mcp` server.

- **Built in (#281):** the adapter lives in the root-workspace crate [`crates/sace-adapter-rs`](../../crates/sace-adapter-rs), which `sace-server` runs **in process** as `RustAdapter` (`Wiring::Rust`, the default for `rust`): every router slot gets its own scratch and target dirs, and parsing / analysis / imports / move planning never wait for a running `cargo check`. Adapter detection registers `rust=builtin`. An explicit `--adapter rust=<path to sace-adapter-rs>` (or `SACE_ADAPTER_RS` for `sace impacted-tests`) keeps the stdio sidecar instead.
- **Standalone sidecar binary:** `sace-adapter-rs`, built from its own Cargo workspace (`[workspace]` in `adapters/rs/Cargo.toml`; package `sace-adapter-rs-sidecar`). Its `main` only calls `sace_adapter_rs::stdio_main()`, so the sidecar and the built-in adapter share one implementation. Dependencies: `syn` 2 (`full`, `extra-traits`, `visit`), `proc-macro2` (`span-locations`), `quote`, `serde`, `serde_json`, `sha2`.
- **Parsing:** `syn::parse_file`, using real byte-offset spans.
- **Validation:** a fast `syn` pass, then a real type check of a warm scratch mirror of the crate. By default that is **direct `rustc`**: the exact invocation Cargo uses is captured once, then replayed with no `cargo` process on warm edits. A warm **`rust-analyzer` daemon** and a **hybrid** of the two are opt-in (see [Engines](#engines-sace_rs_engine)). Every error is mapped back to `symbol_id:line`.
- **Soundness mode:** `StaticSound` for `auto`, `rustc`, `hybrid` and `cargo`, borrowck included. Rust compiles a crate as one unit, so the check always covers the whole crate. Anything rustc rejects is reported, even outside `to_check`. `ra` alone is `TypecheckOnly`.

## Build and run

```bash
cargo build --manifest-path adapters/rs/Cargo.toml
# Raw sidecar: one JSON request per stdin line, one response per stdout line
adapters/rs/target/debug/sace-adapter-rs

# Unchanged sace-mcp server on a Rust crate
sace-mcp --db ./rs.sace.db --language rust \
         --adapter-cmd adapters/rs/target/debug/sace-adapter-rs \
         --import ./path/to/crate
```

From Rust:

```rust
let adapter = StdioAdapter::spawn("rust", SoundnessMode::StaticSound,
                                  "adapters/rs/target/debug/sace-adapter-rs", &[])?;
```

## Protocol methods

| Method | What it does |
| --- | --- |
| `import_repo` | Lists the `.rs` files. Inside a git worktree the list comes from git, which has already applied every `.gitignore`: tracked files (`git ls-files --cached`, including files a `!…/target/…` rule re-includes or that were force-added) are always kept, subject only to dot-dirs and `SACE_EXCLUDE`; untracked, non-ignored files (`--others --exclude-standard`) also skip `node_modules/`, `dist/`, `cdk.out/`, `coverage/`, `__pycache__/` and Cargo build-output `target/` dirs. Outside git (or with `SACE_RESPECT_GITIGNORE=0`) a walk applies the same name rules. A directory named `target` is skipped only when it is build output (`CACHEDIR.TAG`, `.rustc_info.json`, `debug/`, `release/`, or a sibling `Cargo.toml`), so a source module dir such as `src/input/target/` is imported. Each file becomes one container and each top-level item one `SymbolVersion` (`language: "rust"`). Import is `O(S log S)`: about 41 s for the 39,086 files of a large multi-workspace repo. |
| `import_files` | Incremental import for `git_bridge::sync_from_git`. Ids match a full import. |
| `parse_in_memory` | One file (`path`, `content`) imported in memory: exactly what `import_files` returns for a checkout holding only that file (no scratch dir, no workspace scan). `write_file` uses it (#279). |
| `project_container` | Rebuilds `.rs` source deterministically and returns a byte-exact `SymbolMap`. |
| `validate_scoped` | `syn` checks, then the selected engine. Returns errors as `symbol_id:line`, plus `engine`, `backend`, `soundness`, `backend_ms` and the engine details listed below. An optional `engine` param overrides `SACE_RS_ENGINE` for one request. |
| `impacted` | Live symbols that have a resolved edge to the target, or whose `parent_id` is the target. |
| `classify_compat` | `Identical`; `Compatible` (only adds members to an inherent `impl`); `Breaking` for every other change. |
| `compute_derived_writes` | Always `{}`. Rust items have no inferred contracts that change another item's face. |
| `parse_symbol`, `extract_contract`, `resolve_and_extract` | Agent helpers: a body's kind, namespace, name and contract, plus resolved `refs` and candidate targets for unresolved names. |
| `rename_symbol_body` | `{ body, old_name, new_name }` -> `{ body, replacements }`. Lexes the body with `proc_macro2` and renames only identifier tokens. Strings, comments, doc comments, lifetimes, raw identifiers, field and method names (`x.old`) and struct field names (`S { old: 1 }`) are left alone. Identifiers inside macro invocations are renamed. The result is then run through `rustfmt` (edition 2021, else 2024, with the import root's `rustfmt.toml`), so a longer name keeps `cargo fmt --check` green. That only happens when the original body is already rustfmt-stable and the token sequence is unchanged; otherwise, or without `rustfmt`, the renamed body is returned as is (`SACE_RS_FMT_RENAME=0` disables it). |

## Import model

- **Symbols and namespaces.** Each top-level item becomes one symbol:

  | Items | Namespace |
  | --- | --- |
  | `fn`, `const`, `static` | `value` |
  | `struct`, `enum`, `union`, `trait`, `type`, `mod` | `type` |
  | `impl` blocks | `impl` |
  | `macro_rules!` | `macro` |
  | other macro invocations, `extern {}` blocks | `item` |

  - `impl` blocks get stable display names: `impl_Type` or `impl_Trait_for_Type`.
  - Repeated names in one namespace become `name#1`, `name#2`, … For example, two inherent `impl Foo` blocks, or a pair of `#[cfg]` twin fns.
- **Symbol ids** are readable and deterministic: `sym_<file slug>__<name>`. Examples: `sym_src_tax__calculate_tax`, `sym_src_money__impl_Display_for_Money`.
- **Bodies** are the exact source slice, including doc comments, attributes and any comment block directly above the item.
- **`doc`** holds the clean prose of the item's `///`, `/** */` and `#[doc = "…"]` attributes (common indent and `*` decoration removed). The raw attributes stay in the body. `parse_symbol`, `resolve_and_extract` and partial symbols report `doc` too.
- **`external_imports`** are kept verbatim: inner attributes (`#![...]`, `//!` docs), `use …;` (including `pub use` re-exports) and `extern crate`.
  - A `use` written after the first item (the usual crate root: `mod a; mod b;`, then `pub use a::X;`) is a *slot* import. Each item's `order_rank` records how many slot imports precede it (bits 32..44) and, on the last item, how many follow it (bits 44..52). The low 32 bits are the item index. Projection puts every import back where it was written. A file whose imports all come first keeps the dense ranks `0..n`, so older snapshots project exactly as before.
  - Inner attributes always come first, and `extern crate` always sits in the header. An import added by `update_container_imports` joins the header.
  - Separators follow common rustfmt layout. Runs of imports, of inner attributes, and of single-line items of one kind (`mod a;` / `mod b;`, `const`s) are tight; everything else gets one blank line. On this repository full projection is byte-identical for 33/48 files (was 1/48); on 294 files of 13 crates.io crates, 147 (was 105).
- **Containers** whose file defines a `macro_rules!` are `ordering_sensitive`, because textual macro scope depends on order.
- **Contracts** are whitespace-normalized source with bodies stripped:
  - `fn` → the signature, ending in `;`
  - `struct`, `enum`, `type` → the full definition, including `#[derive]` and other non-doc attributes
  - `trait`, `impl` → the header plus every member signature
  - `const`, `static` → `NAME: Type;`
- **`refs`** come from a `syn::visit` pass plus a token scan inside macro invocations (`format!`, `assert!`, …). Resolution follows the crate's module tree, `use` imports, re-exports and globs. Edge kinds:
  - calls give `Calls`
  - type positions give `TypeRef`
  - value uses give `References`
  - `impl Trait for T` gives `Implements` to a local trait
  - `Type::assoc` paths add edges to every `impl` block of `Type`
- **`dep_order`** lists:
  1. the parent module
  2. the declared child modules (`side_effect_only`)
  3. the containers of resolved `use` targets

  Any closure slice therefore pulls in the whole crate, which `cargo check` needs.
- **Hashes:** `body_hash`, `version_hash`, `contract_hash`, `container_hash` and `snapshot_id` are byte-identical to `crates/sace-core/src/model.rs`.
- **Round trip:** project a snapshot, then import it again, and you get the same snapshot.
- **Unparseable files:** a file `syn` cannot parse becomes one verbatim `__file` symbol, so it still round-trips.

## Validation (`validate_scoped`)

1. **Fast `syn` pass**, on the `to_check` symbols, with no cargo involved. It checks:
   - Each body must parse as exactly one item. A parse error returns immediately as `symbol_id:line`.
   - The body must still define the symbol's `display_name`.
   - The signature must match the recorded contract. A mismatch is reported as a `stale contract`, and the suggestion holds the exact `contract_surface`.
   - Every projected file must parse.
2. **Locate the manifest of every checked file.**
   - The adapter uses the import root seen by this process (or `SACE_REPO_ROOT`) that best matches the snapshot's files.
   - For each file in `to_check` it finds the nearest package `Cargo.toml` and asks Cargo for its workspace root (`cargo metadata --no-deps`, cached; one call answers every member). Cargo's own rules decide: `members` globs, `exclude`, a nested standalone `[workspace]`.
   - Each file uses its owning workspace's original manifest. An import of one member can still use package-scoped checking, with Cargo applying the same workspace lints, patches and inherited dependencies.
   - Files are grouped by manifest. Each group gets its own mirror, target dir and locks (taken and released in sorted order) and is checked independently; the diagnostics are merged, and any failing group fails the validation. The report lists the checked `manifest_dirs`.
   - **Affected-subgraph scoping.** In a workspace mirror the check is narrowed from `--workspace` to `cargo check -p <pkg>…`: the members owning the files of the `to_check` symbols, plus every member that depends on them, transitively, through normal, dev or build dependencies. The edges come from the cached `cargo metadata` and are matched by path, so a renamed dependency counts. The metadata cache is keyed on every member's `Cargo.toml`, so a new dependency edge is seen on the next check. The check falls back to `--workspace` when a touched file is build configuration (`Cargo.toml`, `Cargo.lock`, `.cargo/`, `rust-toolchain*`, in any language), a touched file belongs to no member, every member is affected, or `SACE_RS_SCOPE=0`. The report lists the selection as `packages` (`null`: the whole workspace, or a standalone crate).
3. **Mirror into a persistent scratch dir** (`$TMPDIR/sace-adapter-rs/scratch/<hash>`):
   - The base tree (manifest, `Cargo.lock`, `build.rs`, assets) is copied once. Inside git that is every tracked file, every untracked non-ignored file outside build / vendor dirs, plus `Cargo.lock`, `rust-toolchain*` and `.cargo/**` even if ignored. Outside git it is a walk that skips `.git`, `node_modules`, dot-dirs other than `.cargo`, and build-output `target/` dirs.
   - Permission bits are copied too, and re-synced even when the bytes already match, so a repo-local `linker = "scripts/…"` wrapper stays executable.
   - Every `.rs` container in the snapshot is overwritten with its projection, so `.rs` content always comes from the overlay, never from disk.
   - Files are rewritten only when their bytes change, so cargo fingerprints stay warm.
   - Nested workspaces keep their repo-relative layout in the mirror so sibling path dependencies, local patch sources and ancestor Cargo configuration resolve from the same locations.
   - A file lock serialises concurrent adapters that share a scratch dir.
   - Each original manifest gets its own `CARGO_TARGET_DIR` (`$SACE_RS_TARGET_DIR/<hash>`), guarded by a second lock.
     - Cargo's unit hash for a path package is relative to its workspace root. Two mirrors of one package, or two checkouts of one project, would otherwise share `lib<name>-<hash>.rmeta`. Cargo's mtime freshness could then report one mirror's verdict for the other. A broken-but-older mirror would be called `fresh` and accepted.
     - A last-builder marker in that dir makes the next mirror touch its overlay files before cargo runs.
     - The differential test reproduces the false accept with this protection disabled.
4. **Type-check with the selected engine** (next section). Every `error`-level message is mapped through the `SymbolMap` to `symbol_id:line`:
   - Macro expansions are followed back to their call site.
   - Messages look like `error[E0308]: mismatched types — expected `Money`, found `i64` (rustc, src/tax.rs:16)`, or `… (rust-analyzer, src/tax.rs:16)` for a rust-analyzer verdict.
   - The rustc `help:` text becomes the suggestion.
5. **Fail closed.** These all return a `__adapter__` diagnostic, never a pass:
   - a Cargo or manifest error
   - a non-zero exit with no rustc diagnostics
   - a missing manifest
   - a mirror failure
   - an unknown `SACE_RS_ENGINE`

The original repository is never written to.

### Process lifecycle

- Requests are handled one at a time on the main thread. A reader thread keeps reading stdin while a request runs. After a clean EOF, queued requests are still answered and the process exits normally, so `printf '…' | sace-adapter-rs` works.
- A watchdog thread checks the parent pid every 100 ms. If the parent dies (the adapter is reparented), it SIGKILLs every descendant process (`cargo`, `rustc`, `rust-analyzer`, found with `ps`, parents first) and exits at once, even in the middle of a long import or validation.
- Children stay in the adapter's process group, so a signal to the whole group (Ctrl-C on a foreground `sace-mcp`) still reaches a running `cargo check`.
- A parent can also stay alive but close both pipes in the middle of a request. Once stdin is at EOF and a request is running, the watchdog probes stdout about once a second by writing one space and flushing, with no `unsafe` and no new dependency. The space is JSON whitespace, so it can only prefix the reply line being produced. A `BrokenPipe` means nobody can read the reply: the watchdog SIGKILLs the children and exits. A failed reply write does the same. With stdin open, or between requests, stdout is never probed.

### Engines (`SACE_RS_ENGINE`)

| Engine | What runs on a warm edit | Soundness |
| --- | --- | --- |
| `auto` (default) | **Direct `rustc`** with the captured flags. | `StaticSound` |
| `rustc` | Same as `auto`, named explicitly. | `StaticSound` |
| `ra` | **Warm `rust-analyzer`** pull diagnostics. Escalates to direct `rustc` on any fault. | `TypecheckOnly` |
| `hybrid` | Warm `rust-analyzer` first. Its errors reject in milliseconds. An RA-clean edit is then **certified by direct `rustc`**. | `StaticSound` |
| `cargo` | `cargo check --message-format=json` (the differential oracle). | `StaticSound` |

`ra` is fast incremental type checking. rust-analyzer does no borrow checking of moves (`E0382`), no const evaluation and no rustc-only lints, so it can approve code rustc rejects. Use `auto`, `rustc` or `hybrid` when the verdict must be `StaticSound`. In `hybrid`, no rustc-only error can slip through, because every edit RA calls clean is re-checked by rustc.

The `validate_scoped` response reports:

| Field | Meaning |
| --- | --- |
| `engine` | The requested engine. |
| `backend` | What produced the verdict: `syn`, `cargo`, `cargo-capture`, `rustc-direct`, `ra`, `ra+rustc-direct` or `ra+cargo-capture`. |
| `soundness` | `StaticSound`, or `TypecheckOnly` for an `ra` verdict. |
| `backend_ms` | Time inside `validate_scoped` (`cargo_ms` is kept as an alias). `ra_ms` and `rustc_ms` split out the checker time. |
| `escalated`, `ra_fault` | RA was asked, but rustc answered, and why. |
| `ra_pid`, `ra_rss_kib`, `ra_requests`, `ra_open_docs`, `ra_stale_discarded` | Daemon telemetry. |
| `note` | Capture and recycle details. |
| `packages` | The `-p` selection of a scoped workspace check, or `null`. |

#### Direct `rustc` (`src/rustc_direct.rs`)

- **Capture.** On a cold start, or whenever the fingerprint moves, the adapter runs `cargo check --message-format=json` with `RUSTC_WRAPPER` set to the adapter binary itself and `SACE_RS_CAPTURE_OUT=<dir>`.
  - No extra binary or script is involved.
  - For every primary unit (`CARGO_PRIMARY_PACKAGE`, not `build_script_*`, not a `--print` probe), the wrapper records the `rustc` path, argv, cwd and environment, then runs the real `rustc`, so Cargo builds every dependency normally.
  - Overlay files are touched first, so Cargo re-runs `rustc` even for units it considers fresh.
  - The capture run's own diagnostics are the verdict for that call.
  - A capture is cached only when the build succeeds and no primary unit stayed fresh, so a partial unit set is never replayed.
- **Replay.** Units run in `--extern` dependency order with Cargo's exact flags (`--error-format=json`, `--emit=dep-info,metadata`, its `-C incremental` dir).
  - `--out-dir` is redirected to `<scratch>/direct-out`, and `--extern`s between local units point there. Cargo's own target dir is never written by a replay.
  - The JSON diagnostics go through the same mapper as `cargo check`, so verdicts and `symbol_id:line` diagnostics are identical. The differential test checks this for `E0308`, `E0061`, `E0425` and `E0382`.
- **`invDirectRustcCoherent`.** Before every replay, the fingerprint is recomputed and must equal the one taken at capture. Any drift drops the entry and re-captures through Cargo. The fingerprint covers:
  - the mirror's `Cargo.toml`, `Cargo.lock` and `.cargo/config*`
  - the `rustc` binary
  - every dependency artifact the capture build reported, as `(path, len, mtime)`
  - every non-local `--extern`
  - `-L` dirs and `OUT_DIR`
  - the crate roots
  - for each pinned proc-macro: the content of every source its dep-info lists, and of its `Cargo.toml`
  - for a `-p` capture: the content of every projected or deleted file outside the selection
- **Replay rejected.** A crate-loader error (`E0463`, `E0460`, `E0514`, …), a spawn failure, or a non-zero exit with no error diagnostic also drops the entry and re-captures.
- **Replay safety.** A capture is cached only if replay can reproduce cargo exactly. Otherwise the package stays on `cargo-capture`, which is sound but slower. Each `--extern` must be one of these:
  - another captured unit's redirected `.rmeta`/`.rlib`
  - a dependency artifact cargo reported for the capture
  - the `.dylib` of a pinned primary proc-macro (below)

  Nothing is ever linked stale. A primary build script must declare `rerun-if-changed` or `rerun-if-env-changed`. Without one, cargo re-runs it on every package edit, which replay cannot do. Its `rerun-if-changed` paths, walked recursively for directories, are part of the fingerprint.
- **Primary proc-macros.** The unit that links a primary proc-macro crate (`--crate-type proc-macro` with a `link` emit) is pinned: it is never replayed, and dependents keep loading the `.dylib` built at capture. Its sources are fingerprinted by content, so an edit to a crate that only uses the macro replays directly, and an edit to the proc-macro crate re-captures through cargo. A proc-macro that links another primary unit, or one without readable dep-info, is never cached.
- **Scoped captures.** A `-p` capture is cached per selection (the cache key lists the packages). Members outside the selection are ordinary prebuilt dependencies: cargo's artifacts for them are fingerprinted, and so is the content of every projected file outside the selection. A change to one of them (a peer's commit in the snapshot) therefore re-captures instead of replaying against a stale `.rmeta`.
- **CPU budget (every engine).** Each cargo the adapter runs (check, capture, `metadata`) and each replayed `rustc` runs through `/usr/bin/nice -n $SACE_BUILD_NICE` (default 10, `0` disables it, skipped when `/usr/bin/nice` is missing). No QoS / `taskpolicy` class is used, so Apple Silicon keeps the work on performance cores. Unless `CARGO_BUILD_JOBS` is already set, cargo gets `SACE_CARGO_JOBS`, or a third of the cores clamped to 2–6, so concurrent validations do not oversubscribe the machine.
- **Bounded cache.** At most `MAX_FLAG_CACHE = 16` entries, with least-recently-used eviction.

#### Warm rust-analyzer (`src/ra_daemon.rs`)

**Prerequisite:** the `rust-analyzer` component of the toolchain that runs cargo: `rustup component add rust-analyzer`. The repository's `rust-toolchain.toml` does not list it. Without it, `ra` and `hybrid` escalate every call to direct `rustc` (verdicts stay sound), and the RA e2e test and the benchmark fail.

- **Binary.** One persistent child, located by `SACE_RUST_ANALYZER`, then the `rust-analyzer` next to `$CARGO` (same toolchain), then `rustup which rust-analyzer`, then `PATH`.
  - It speaks LSP over stdin/stdout with `Content-Length` framing.
  - It is rooted at a base-only mirror (`<scratch>/ra`), and its build data lives in `rust-analyzer/` inside the per-manifest target dir.
  - Configuration: `cfg(test)` follows the call's all-targets decision (see [Limitations](#limitations)), no flycheck, no file watching, cache priming on.
- **Readiness.** The adapter waits up to `SACE_RS_RA_INIT_TIMEOUT_MS` for `experimental/serverStatus` `quiescent` and for the first diagnostic pull, which type-checks the sysroot. A daemon that is still loading escalates the call and keeps warming. Later pulls are bounded by `SACE_RS_RA_TIMEOUT_MS`.
- **`invNoStaleDiagnostics` / `invOverlayMatchesSnapshot`.** Every projected file that differs from disk is synced with `didOpen` or `didChange`.
  - Each URI's `doc_version` increases monotonically, and survives close and reopen.
  - RA processes these notifications synchronously, before the following LSP 3.17 `textDocument/diagnostic` pulls, which are matched by request id. Answers to abandoned requests are dropped.
  - A pushed `publishDiagnostics` with any version other than the current one is discarded.
  - A file that leaves the overlay is reverted with a full-text `didChange` to its on-disk content. Never `didClose`: RA reloads closed files from disk asynchronously, so an immediate pull can return the old overlay's errors.
  - A file that existed only in memory and leaves the overlay forces a daemon restart.
- **`invMemoryAndProcessBounded`.**
  - At most `SACE_RS_RA_MAX_VFS_OVERLAYS` open documents (default 256, at least 1). Least-recently-used documents whose text equals disk are closed first. An edit that needs more escalates.
  - A request budget (`SACE_RS_RA_MAX_REQUESTS`) and an RSS budget (`SACE_RS_RA_MAX_RSS_MIB`) are enforced. RSS is sampled with `ps -o rss=`, or `/proc/<pid>/status` on Linux. Over budget, the daemon is shut down gracefully (`shutdown`/`exit`, then kill) and respawned on the next call.
  - `Drop` always kills and reaps the child.
  - If the adapter itself is SIGKILLed, RA sees EOF on stdin and exits.
- **`invFailClosedOnDaemonFault`.** All of these escalate the call to direct `rustc`, and this module never approves:
  - spawn failure, crash or EOF, timeout, or an LSP error response (except retried `ContentModified` or cancellation)
  - `health` not `ok`
  - a manifest or crate-graph change (the daemon restarts)
  - an RA error code that is not a real rustc code (`E####`)

  The daemon is killed on faults and kept on not-ready.
- **Mapping.** Severity-1 diagnostics only. The 0-based LSP line is mapped through the same `SymbolMap` as rustc. Files of `tests/`, `benches/` and `examples/` are only pulled when the call checks all targets, matching `cargo check`.

#### Measured latency

From `rust_validator_latency_and_rss_benchmark`: debug adapter, Apple Silicon, warm, N=8 edits per cell, p50.

- **wall** is the full JSON-RPC round trip, including snapshot decoding and `syn` projection.
- **checker** is rust-analyzer plus rustc or cargo time only.

| Crate | Engine | Clean edit, wall | Clean edit, checker | Rejected edit, wall | Rejected edit, checker | RA RSS |
| --- | --- | --- | --- | --- | --- | --- |
| fixture (3 files) | `cargo` | 34 ms | 31 ms | 35 ms | 32 ms | — |
| | `rustc` | 24 ms | 21 ms | 25 ms | 22 ms | — |
| | `ra` | 3 ms | 1 ms | 3 ms | 1 ms | 519 MiB |
| | `hybrid` | 32 ms | 28 ms | 5 ms | 2 ms | 527 MiB |
| `crates/sace-engine` | `cargo` | 117 ms | 85 ms | 124 ms | 93 ms | — |
| | `rustc` | 88 ms | 57 ms | 101 ms | 68 ms | — |
| | `ra` | 41 ms | 11 ms | 41 ms | 11 ms | 790 MiB |
| | `hybrid` | 105 ms | 72 ms | 43 ms | 12 ms | 802 MiB |

Reading the numbers:

- Direct `rustc` removes about a third of the checker time: 85 → 57 ms on `sace-engine`, 31 → 21 ms on the fixture.
- The rest of the wall time is the debug adapter's snapshot decoding and projection.
- A `hybrid` clean edit costs RA plus rustc, so it is slightly slower than `rustc` alone. A `hybrid` rejection never spawns rustc.
- rust-analyzer's RSS (about 0.5–0.8 GiB) is the price of the 11 ms warm answer.

Measured on this repository's `crates/sace-core/src`, debug build: 145 symbols, 10 containers and 457 edges, imported in about 1.2 s. The first `cargo check`, including the bundled sqlite and zstd builds, takes about 9–12 s. Warm re-checks after a one-symbol edit take about 0.1–0.5 s.

### Limitations

- **`#[cfg(test)]` code.** A call checks every target (`cargo check --all-targets`, and the captured `--test` units under direct rustc) when any symbol in `to_check`:
  - mentions `cfg(test)` or `#[test]`
  - lives under a package's `tests/`, `benches/` or `examples/`
  - lives in a file reached through an out-of-line `#[cfg(test)] mod x;` (`x.rs`, `x/mod.rs`, its `#[path]`, and every file below `x/`)

  Inline test modules have caller edges to what they use, and so do out-of-line ones (`use super::*;`, `crate::f`). Integration tests, examples, benches, `src/bin/*` and a `src/main.rs` next to `src/lib.rs` resolve the library by its crate name: `[lib] name`, else `[package] name` from the package's `Cargo.toml` (`-` becomes `_`), else the package directory name. So `use my_crate::f;` and `my_crate::f()` give real edges, re-exports included. A lib signature change therefore puts those tests in `to_check`, and the test targets get checked. Other calls check only the lib and bin targets. `SACE_RS_ALL_TARGETS=1` always checks all targets and `=0` never does.
- **Missing containers fail closed:** a live `to_check` symbol whose container is not in the snapshot gets a diagnostic. Without it, cargo would never see the symbol.
- **Unresolved paths.** Method calls (`x.foo()`), trait-method dispatch and paths that point INTO inline `mod {}` blocks from outside are not resolved into `refs`. They are still type-checked, because cargo checks the whole crate. Paths inside an inline module resolve from that module: `use super::x;`, `use super::*;` and `super::x` all reach the enclosing module.
- **Ignored files.** Inside git, small gitignored build inputs are mirrored too, so a crate that `include_str!`s a generated file validates (`SACE_RS_MIRROR_IGNORED`). Dot-files and dot-dirs (`.env`) are never mirrored, and neither are build-output `target/` dirs or `node_modules/`, `dist/` and the like. Gitignored files created after the first check in a process are picked up only after an adapter restart.
- **Workspace membership** is cached by the content of every `Cargo.toml` that decides it: the package's, its workspace root's, and every manifest between it and the import root. Editing `members` / `exclude`, or adding an outer `[workspace]`, takes effect on the next check.
- **Whole-file deletes.** A container removed by `delete_container` leaves only tombstones. Its path (remembered from earlier snapshots, else found on disk by its id) still routes the check to the right manifest, and the file is removed from the mirror. A dangling `mod x;` is therefore rejected (`E0583`) instead of compiling against the copy on disk. The next check that keeps the file restores it.
- **Relative path dependencies outside the imported repository.** A nested workspace check fails closed when a relative dependency resolves beyond the repo mirror.
- **Lost comments.** Comments at the end of a file, after the last item, are not kept. Neither is a trailing comment on the same line as an item's closing token. The projection is a fixed point after the first import.

## Environment variables

| Variable | Effect |
| --- | --- |
| `SACE_REPO_ROOT` | Import root used to locate `Cargo.toml` when this process did not import the repo (set by `sace-mcp --import/--repo-root`). |
| `SACE_RS_SCRATCH_DIR` | Scratch mirror location. |
| `SACE_RS_TARGET_DIR` | Root of the per-manifest `CARGO_TARGET_DIR`s used for checks. |
| `SACE_RS_ALL_TARGETS` | Unset: check all targets only when the call needs it (`cfg(test)`, `#[test]`, `tests/`, `benches/`, `examples/`). `1`: always run `cargo check --all-targets`. `0`: never. |
| `SACE_RS_OFFLINE=1` | Pass `--offline` to cargo. |
| `SACE_RS_ENGINE` | `auto` (default), `rustc`, `ra`, `hybrid` or `cargo`. |
| `SACE_RS_SCOPE` | `0` disables affected-subgraph `-p` scoping: a workspace mirror is always checked with `--workspace`. |
| `SACE_RUST_ANALYZER` | rust-analyzer binary for `ra` and `hybrid`. |
| `SACE_RS_RA_INIT_TIMEOUT_MS` | Budget for workspace load plus the first pull (default 15000). |
| `SACE_RS_RA_TIMEOUT_MS` | Budget for each warm diagnostics round (default 5000). |
| `SACE_RS_RA_MAX_REQUESTS` | LSP requests before the daemon is recycled (default 500). |
| `SACE_RS_RA_MAX_RSS_MIB` | Daemon RSS cap before it is recycled (default 1024). |
| `SACE_RS_RA_MAX_VFS_OVERLAYS` | Open overlay documents; a call whose projection differs from disk in more files escalates to rustc (default 256, at least 1). |
| `SACE_RS_RA_TRACE` | Log the LSP traffic to stderr. |
| `SACE_RS_CAPTURE_OUT` | Internal. Set only on the capture `cargo check`, where it makes the binary act as `RUSTC_WRAPPER`. |
| `SACE_CARGO` / `CARGO` | Cargo binary. |
| `SACE_CARGO_JOBS` | `CARGO_BUILD_JOBS` for the adapter's cargo runs when `CARGO_BUILD_JOBS` is unset (default: cores / 3, clamped to 2–6). An explicit `CARGO_BUILD_JOBS` always wins. |
| `SACE_BUILD_NICE` | Niceness of the adapter's cargo and replayed `rustc` runs: default 10, `0` disables it, capped at 19. Applied through `/usr/bin/nice` only when it exists. |
| `SACE_EXCLUDE` | Comma-separated directory names to skip during import, tracked or not. |
| `SACE_RS_MIRROR_IGNORED` | Gitignored files in the mirror. Unset or `smart`: files up to 1 MiB; a wholly ignored dir only while it holds at most 512 files and 8 MiB. `all`: no size limits. `0`/`off`: none. |
| `SACE_RS_FMT_RENAME` | `0`/`off` disables the `rustfmt` pass after `rename_symbol_body`. |
| `SACE_RUSTFMT` | `rustfmt` binary for that pass (default `rustfmt` on `PATH`). |
| `SACE_RS_TEST_HOOKS` | `1` enables the `__sleep_ms` test-only method (lifecycle tests). |

## Tests

`crates/sace-sim/tests/it/rs_adapter_e2e.rs` builds this crate automatically (`cargo build --manifest-path adapters/rs/Cargo.toml`) and covers:

1. Import of a multi-file crate (`Cargo.toml`, `src/lib.rs`, `src/money.rs`, `src/tax.rs`):
   - hash parity with core
   - `SqliteStore` persistence
   - projection and re-import as an exact fixed point
   - `cargo check` passing on the projected crate
2. Concurrent edits to two `pub fn`s in `src/tax.rs`, then a breaking `calculate_tax(i64, f64)` → `calculate_tax(Money, f64)` change racing a stale caller. Real rustc rejects Agent D at `sym_quick_quote:2` with `E0308`.
3. Dogfooding on `crates/sace-core/src` of this repository:
   - `search_symbols`, `read_symbol` and `callers` through the in-process `McpServer`
   - a clean edit staged through `sace-mcp` commits after real `cargo check`
   - an injected type error is rejected by rustc at the exact `symbol_id:line`
   - the real tree is never modified

4. `rust_direct_rustc_matches_cargo_check_including_borrowck_and_manifest_invalidation`: `cargo` and direct `rustc` give identical `(symbol_id, line, message, suggestion)` lists for a clean edit, `E0308`, `E0061`, `E0425` and `E0382`. The test also checks re-capture after a `Cargo.toml` edit, after a new path dependency, and after a deleted dependency `.rmeta`.
5. `rust_warm_ra_daemon_no_stale_diagnostics_crash_fallback_and_memory_bounds` covers:
   - a 9-step clean/break/fix sequence across two files on one warm daemon, with no stale diagnostics
   - `hybrid` catching `E0382` through rustc certification, and fast-rejecting `E0308` with no rustc run
   - a SIGKILLed daemon, and a missing binary, both escalating to rustc
   - the request and RSS budgets recycling the daemon
   - zero surviving rust-analyzer processes after a clean adapter exit and after an adapter SIGKILL
6. `rust_validator_latency_and_rss_benchmark` prints the table above.
7. Field-trial regressions (each fails on the adapter before the fix):
   - `rust_nested_standalone_workspace_validates_against_its_own_manifest`: a nested `[workspace]` crate imported from the repo root is mirrored alone and checked against its own manifest; a cross-workspace check runs both groups.
   - `rust_mirror_keeps_repo_local_linker_executable`: a `.cargo/config.toml` linker wrapper keeps `+x`, and a crate with a build script validates.
   - `rust_tracked_source_under_target_dir_is_imported_and_mirrored`: a tracked `src/target/mod.rs` under a `**/target/` ignore rule is imported and checked, while `target/debug` stays out.
   - `rust_cfg_test_modules_are_resolved_and_type_checked_by_default` and `rust_rename_updates_cfg_test_modules_and_stale_tests_reject_commit`: inline test modules get caller edges, a test-only `E0308` is rejected by default (cargo and warm direct rustc), `rename_symbol` rewrites the test modules, and stale tests reject a commit with `E0061`.
   - `rust_adapter_exits_and_kills_children_when_parent_dies_mid_request`, `rust_adapter_children_share_its_process_group_for_group_signals` and `rust_adapter_answers_queued_requests_after_clean_stdin_eof`.

`SACE_RS_ADAPTER_BIN=<path>` runs the suite against a prebuilt adapter binary instead of building one.

Unit tests (`cargo test --manifest-path adapters/rs/Cargo.toml`) also cover, several against the real toolchain:
- byte-exact projection of `mod` / `use` interleavings and of re-export-only crate roots, rank stability, and import edits
- `doc` extraction
- crate-name edges from `tests/`, `examples/`, `src/bin/` and `src/main.rs`
- out-of-line `#[cfg(test)]` modules, with real `cargo check --all-targets` rejecting stale test callers
- membership-cache invalidation
- ancestor cargo config inheritance
- mirroring a gitignored `include_str!` input
- whole-file deletes
- the `rustfmt` rename guards
- stdout probing

`tests/lifecycle_e2e.rs` runs the real binary. A peer that closes both pipes mid-request makes it exit and kill its children while the parent lives. A one-shot pipe still gets every reply.

The original unit tests cover flag parsing and replay argv, topological order, the fingerprint, the LRU flag cache, capture files, LSP framing, the version gate, VFS diffing and eviction, glob cycles and a 15-module dense glob mesh (exact results, bounded module visits, memo hits), linear `CrateIndex::build` + `refs_for` on synthetic crates, inline test-module resolution, tracked `target/` sources, mirror listing and permission sync, snapshot/mirror path mapping, and `cfg(test)` detection.

```bash
cargo test -p sace-sim --test it rs_adapter_e2e -- --nocapture
```
