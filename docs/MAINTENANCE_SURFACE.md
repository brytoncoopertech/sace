# SACE Maintenance Surface & 3-Ring Architecture

A common question about symbol-addressed tools is: *"If languages and frameworks keep evolving, does maintaining SACE turn into an endless treadmill?"*

SACE answers this by separating the repository into **three concentric rings** with sharply different rates of change. Roughly **55%** of the codebase has zero language or framework churn, **~42%** tracks slow language/compiler specs through thin official-compiler wrappers, and only **~3%** holds fast-moving framework or test-runner heuristics (which are isolated behind declarative config and runtime harvesting).

## The Three Rings

| Ring | What lives here | Approximate share | Churn rate | Upstream trigger |
|---|---|---:|---|---|
| **Ring 0: Frozen Substrate & Proofs** | `sace-model`, `sace-engine` (commit protocol, N-way causal merge, GC, staleness, impact, PR slicing, universal `Provides`/`Consumes` linker, downward ratchet), `sace-store-sqlite`, `sace-git`, `sace-mcp`, `sace-server`, `sace-sim`, `models/` (Quint), `proofs/` (Lean 4) | ~55% | **Zero** for language or framework releases | Only SACE's own concurrency, storage, or MCP protocol semantics |
| **Ring 1: Thin Language Adapters** | [Core adapters for SACE and Worth](#core-sace--worth) and [experimental adapters](#experimental--parked) | ~42% | **Slow** (~1-2x/year per language) | New language syntax or compiler/parser major versions |
| **Ring 2: Framework & Runner Surface** | Declarative boundary rule packs (`.sace/bridges.toml`), route/template extractors, test-runner argument narrowing | ~3% | **Fastest** (isolated as data where possible) | New framework router/template APIs or test-runner CLI changes |

## Why This Avoids an M x N Explosion

1. **Delegation over re-implementation (Ring 1):** Compiler-backed adapters wrap each language's official parser and type-checker (`typescript`, `rustc`/`syn`/`rust-analyzer`, `nikic/php-parser`/`phpstan`, Python `ast`/`pyright`). Most language additions arrive automatically with an upstream dependency bump rather than custom parser rewrites.
2. **M + K boundary protocols instead of M x N pairwise bridges (Ring 2):** Cross-language relationships flow through a single generic `Provides`/`Consumes` linker in `crates/sace-engine/src/bridges.rs` over neutral boundary keys (`http:`, `sql:table:`, `sql:col:`, `env:`, `event:`, `script:`, `contract:`). Adding a new language or framework emits keys into that shared namespace without touching any other adapter.
3. **Declarative `.sace/bridges.toml` for long-tail frameworks:** Repositories with custom in-house routers, RPC wrappers, or event buses declare linear-time matching rules in `.sace/bridges.toml` instead of waiting for a SACE release.
4. **Runtime call-edge harvesting (`EdgeKind::ObservedRuntime`):** For dynamic languages where static analysis hits reflection or magic dispatch, `run_tests(record_runtime_edges: true)` harvests real `(caller -> callee)` transitions during test execution and feeds them into `callers`, `impact`, `graph_health`, and `list_unresolved`.
5. **Safe fallback for unadapted files:** Any file without a dedicated language adapter still lives cleanly in SACE via config/raw handling and lossless Git export.
6. **Language syntax lives only in adapters:** Visibility vocabularies, test recognition, test-disabling markers and test probe markers are `LanguageAdapter` hooks (`is_public`, `is_test`, `skipped_test_markers`, `test_probe_markers`), and single-file parsing is `parse_in_memory` (see [Writing an adapter](WRITING_AN_ADAPTER.md)). A syntax change touches one adapter (or the stdio per-language table in `crates/sace-adapter-stdio/src/conventions.rs`), never `sace-engine` or `sace-mcp`.

---

## Ring 1 Maintenance Inventory (Language Adapters)

Keep each adapter entry current when updating an upstream compiler or parser.



### Core (SACE & Worth)

`cargo xtask ci` runs the core suites.

Native TypeScript validation runs the compiler `[adapters.typescript] checker` selects in `sace.toml` (default `auto`: `tsgo`, else `tsc`; for each, a project-local `node_modules/.bin` one wins over the server's `PATH`). With a `tsgo` that serves pull diagnostics, it checks staged sources **in place**: a warm `tsgo --lsp` rooted at the checkout overlays only the staged bytes, so the project's own `include` (ambient `.d.ts`), JSON imports, `extends` from packages and linked installs resolve as `tsc -p` sees them. The adapter keeps one warm server per checkout root and `tsgo` (at most four, least recently used shut down first), each behind its own lock. It falls back to the scratch `tsgo` / `tsc` CLI check when a staged config differs from the checkout, a configured `layout_project` is not the target's natural `tsconfig.json`, a target has no `tsconfig.json` / `jsconfig.json`, a source the snapshot deletes is still on disk, `checker = "tsc"`, or `SACE_TS_LSP=0`. A checker finding inside an unchecked module-level import (e.g. `TS2307` on `__import_N`) is reported on the file's checked symbol, prefixed `module import:`; findings inside unchecked sibling declarations are ignored whatever their code. `SACE_TS_EXTERNAL_TIMEOUT_MS` bounds each checker run or language-server request (default 60 s). Set `SACE_TS_OXLINT=1` to run `oxlint` as part of validation.

The server's Python route uses the in-process Ruff syntax gate and starts a checker only during validation. It tries `ty`, then `pyrefly`, then `SACE_PY_CHECKER` if set or `pyright` and `mypy` on `PATH`. The configured value is a program name or executable path. A custom name uses the Pyright JSON interface. With no checker installed, validation runs the syntax gate. Type checkers receive the projected Python files and tracked `pyproject.toml`, `ty.toml`, `pyrightconfig.json`, `mypy.ini`, and `setup.cfg`. Executable checker configuration, such as mypy plugins and Pyrefly script commands, is rejected. An explicit `python=<program>,<args>` registration selects the stdio adapter.

| Adapter | Location | Upstream Compiler / Parser | What can trigger an update | Primary Regression Suite |
|---|---|---|---|---|
| TypeScript / JavaScript (`--adapter typescript=builtin`) | `crates/sace-adapter-ts` | Oxc parser, semantic analysis and resolver, with warm in-place `tsgo --lsp` (scratch `tsgo` / `tsc` CLI fallback) and opt-in `oxlint` (`SACE_TS_OXLINT=1`) | TS syntax, module resolution or compiler diagnostic format changes | `cargo test -p sace-adapter-ts` + `sace-server` registry tests |
| TypeScript / JavaScript (stdio override) | `adapters/ts` | `typescript` Compiler API (`tsgo` / `tsc`) | TS syntax, declaration forms and module resolution flags | `npm --prefix adapters/ts test` + `sace-sim` (`ts_adapter`, `overloads`) |
| Rust (built in, in-process; `adapters/rs` is a thin stdio sidecar over the same crate) | `crates/sace-adapter-rs` | `syn`, `cargo`, `rustc`, optional `rust-analyzer` | New Rust editions/syntax, Cargo JSON message schema changes, proc-macro/workspace changes | `cargo test -p sace-adapter-rs` + `cargo test --manifest-path adapters/rs/Cargo.toml` + `rs_adapter_e2e` |
| Python (`python=builtin`) | `crates/sace-adapter-py` | Ruff Python parser, ephemeral `ty`, `pyrefly`, or the configured fallback | New Python syntax, Ruff AST or checker diagnostic formats | `cargo test -p sace-adapter-py` |
| Python stdio override | `adapters/py` | Python stdlib `ast` | New Python AST nodes across minor releases | `python3 -I -B adapters/py/test_sace_adapter_py.py` + `py_adapter_e2e` |
| Quint (`.qnt`) | `adapters/quint` ([README](../adapters/quint/README.md)) | `@informalsystems/quint` (in-process parser, name resolution, type / effect / mode checker; `quint typecheck` CLI fallback) | New Quint declaration / expression syntax, `@informalsystems/quint` library API or `QNT` error-code changes, `quint typecheck` / `quint test` CLI output changes | `npm --prefix adapters/quint test` + `sace-sim` (`quint_adapter`) |
| Lean 4 (`.lean`) | `adapters/lean` | `lean` / Lake from the project's `lean-toolchain` | Lean command syntax or Lake target and diagnostic changes | `cargo test --manifest-path adapters/lean/Cargo.toml` |
| Markdown | `crates/sace-adapter-md` | Pure-Rust std parser | Rarely (CommonMark / GFM heading & link rules) | `cargo test -p sace-adapter-md` |
| HTML / SVG / Templates | `crates/sace-adapter-html` | Pure-Rust std parser | Rarely (HTML5 + Angular/Blade template syntax) | `cargo test -p sace-adapter-html` |
| CSS / SCSS / Sass / Less | `crates/sace-adapter-css` | Pure-Rust std parser | New CSS at-rules / nesting syntax | `cargo test -p sace-adapter-css` |
| Vue / Svelte / Astro (`--adapter sfc=builtin`) | `crates/sace-adapter-sfc` | SACE HTML and CSS parsers, Oxc, optional framework CLIs | Framework component syntax and checker diagnostic formats | `cargo test -p sace-adapter-sfc` |
| Config (JSON/TOML/YAML/Env/CI) | `crates/sace-adapter-config` | Pure-Rust std parser | GitHub Actions / Compose / `.env.example` schema additions | `cargo test -p sace-adapter-config` |
| Generic Text / Passthrough (`.txt`, `.tmpl`, `.gotmpl`, `.nix`, `.nsi`, `.ini`, `.cfg`, `.csv`, ... or `SACE_TEXT_EXTENSIONS` globs; `--adapter text=builtin[:<pattern>,...]`) | `crates/sace-adapter-text` | None: lossless whole-file bytes (UTF-8 / NUL / 8 MiB guards, std-only glob matcher) | Rarely (new default extensions; registered as the router's fallback, so a configured specific adapter always keeps its files) | `cargo test -p sace-adapter-text` + `text_containers_e2e` |



### Experimental / Parked

These adapters remain available for explicit registration. Run their dedicated suites with `cargo xtask ci --all-adapters`. Shared workspace tests still cover integrations such as routing and promotion.

| Adapter | Location | Upstream Compiler / Parser | What can trigger an update | Primary Regression Suite |
| PHP | `adapters/php` | `nikic/php-parser`, `phpstan`, Composer autoload | New PHP syntax, PHPStan JSON diagnostic changes, PSR-4 / monorepo autoload conventions | `php adapters/php/tests/run.php` (`unit`, `mcp_e2e`, `move_e2e`) |
| Go | `adapters/go` ([README](../adapters/go/README.md)) | Go stdlib `go/parser` / `go/ast` / `go/types` / `go/printer`, `go list -export` (validation mirror), `go test` | New Go syntax or `go/types` API across Go minor releases, `go list` JSON / export-data changes, `go.mod` / `go.work` / `toolchain` directive changes, `go test` flag changes | `go vet ./... && go test -race ./...` in `adapters/go` + `go_adapter_e2e` |
| Vue / Svelte / Astro SFC (`.vue`, `.svelte`, `.astro`; languages `vue` / `svelte` / `astro`) | `adapters/sfc` ([README](../adapters/sfc/README.md)) | `typescript` Compiler API for `<script>` / frontmatter blocks; `vue-tsc` / `svelte-check` / `astro check` conventions for props | New SFC block syntax (Vue macros, Svelte runes / snippets, Astro directives), compiler major versions, props-declaration forms (`defineProps`, `$props()`, `interface Props`) | `npm --prefix adapters/sfc test` + `sfc_adapter_e2e` (fixtures in `adapters/sfc/fixtures/`) |
| Swift | `adapters/swift` ([README](../adapters/swift/README.md)) | Apple `swift-syntax` (`SwiftParser`, `600.0.0..<602.0.0`; zero-dependency lexer fallback with `SACE_SWIFT_ZERO_DEP=1`), SwiftPM `Package.swift` | New Swift syntax or `swift-syntax` major versions (they track compiler releases), XCTest / Swift Testing (`@Test`, `@Suite`) conventions, SwiftPM target-layout changes | `swift build` in `adapters/swift` + `swift_adapter_e2e` (fixture `adapters/swift/Tests/Fixtures/SamplePkg`; live `swift` checks skip without a toolchain) |
| SQL | `crates/sace-adapter-sql` | Pure-Rust std parser | New DDL clauses across Postgres/MySQL/SQLite | `cargo test -p sace-adapter-sql` |
| Terraform / HCL (`.tf`, `.tfvars`; `--adapter hcl=builtin`) | `crates/sace-adapter-hcl` | Pure-Rust std HCL2 parser (no third-party deps) | New HCL2 expression syntax or Terraform/OpenTofu block types (`moved`, `import`, `check`, `removed`) | `cargo test -p sace-adapter-hcl` (unit + `engine_e2e`) |

---

## Ring 2 Maintenance Inventory (Frameworks, Bridges & Test Runners)

Keep Ring 2 changes declarative (`.sace/bridges.toml` or data tables) whenever possible.

| Surface | Location | Frameworks / Tools Covered | Primary Regression Suite |
|---|---|---|---|
| Built-in TS/JS boundary rules | `crates/sace-engine/src/bridges.rs` | Express, Fastify, Hono, NestJS routes; `process.env` / `import.meta.env`; SQL string literals | `cargo test -p sace-engine` + `bridges_e2e` |
| HTTP client scanner | `crates/sace-engine/src/cross_lang.rs` (`http`) | `fetch`, `$fetch`, `ofetch`, `ky`, `got`, `useFetch`, `axios`, Angular `HttpClient` | `http_bridge_e2e` |
| Angular template bridge | `crates/sace-engine/src/cross_lang.rs` (`angular`) & `sace-adapter-html` | `.component.html` bindings, `@if`/`@for`/`@switch`/`@defer`/`@let`, `*ngIf`/`*ngFor`, component selectors | `cargo test -p sace-adapter-html` + `sace-engine` |
| SFC component props & templates | `adapters/sfc/src/` (`vue.ts`, `svelte.ts`, `astro.ts`, `check.ts`) | Vue `defineProps` / `defineEmits` / slots, Svelte `$props()` / `{#snippet}`, Astro `Astro.props` / `<slot>`; parent -> child prop checks | `npm --prefix adapters/sfc test` + `sfc_adapter_e2e` |
| Laravel framework facts | `adapters/php/src/` | `Route::*`, Policy dispatch, `__invoke`, Blade views, PSR-4 moves | `adapters/php/tests/` |
| Python / Rust framework routes & env | `adapters/py/sace_adapter_py.py`, `crates/sace-adapter-rs/src/bridges.rs` | FastAPI, Flask, Django; Axum, Actix, Rocket; `os.environ` / `std::env::var` | `test_sace_adapter_py.py`, `sace-adapter-rs` tests, `bridges_e2e` |
| Affected-test narrowing | `crates/sace-mcp/src/runner_port/` and `runner_impact.rs`; `sace impacted-tests` (`crates/sace-server/src/cli/impacted.rs`) | Cargo, cargo-nextest (`-E` filterset + `-p` owning packages), pytest, Node, PHPUnit, Go, SwiftPM, Xcode, Gradle, Quint, Vitest, Nx, Bun, Jest, Deno, Playwright and config-only suite templates. | `cargo nextest run -p sace-mcp -p sace-server -p sace-sim` |
| Runtime call-edge tracers | `crates/sace-mcp/src/runtime_trace.rs` | Python `sys.setprofile` (neutral file:line -> symbol ingestor) | `graph_audit_e2e` |



### Cross-language contracts

**Cross-language contracts** (`crates/sace-engine/src/cross_lang.rs`) bind a producer record type in one language to consumers in others, using a comment that native compilers ignore:

```rust
// @sace-contract QuoteResponse producer
pub struct QuoteResponse { pub quote_id: String, pub total_cents: i64 }
```

```ts
export interface QuoteResponse {
  // @sace-contract QuoteResponse consumer   (TS: put the directive inside the braces)
  quote_id: string;
  total_cents: number;
}
```

```python
# @sace-contract QuoteResponse consumer
@dataclass
class QuoteResponse:
    quote_id: str
    total_cents: int
```

- **Syntax:** `<Name>` is case-sensitive and matches `[A-Za-z0-9_.:/-]+`. The role is `producer` (the default) or `consumer`. Put exactly one space after `@sace-contract` and place the directive in the declaration body. Anything else is rejected as a malformed directive.
- **Edges:** each consumer gets an `EdgeKind::CrossLangContract` edge to the producer. `callers`, the reverse-edge index and the Phase 1/2 commit guards therefore all see cross-language dependents.
- **Rejected commits:** the commit is rejected, with the diagnostic anchored to the consumer's field line, when:
  - the producer drops or renames a field a consumer requires;
  - a field's type changes incompatibly;
  - a field the consumer requires becomes optional in the producer;
  - a consumer has no producer;
  - a contract has two producers;
  - a tagged type can't be read as a record.
- **Atomic updates:** a producer and all of its consumers can be changed together in one transaction.



### Repository boundary rules

**Boundary bridges** (`crates/sace-engine/src/bridges.rs`) link protocol endpoints across languages with no annotation at all. Adapters append `provides <key>` / `consumes <key>` lines to contract surfaces; the engine adds built-in TypeScript / JavaScript rules, SQL string-literal scanning and the repo's own rules. Every consumer of a key gets a `CrossLangContract` edge to every provider, so `callers`, `impact` and `slice_pr` cross the boundary:

| Key | Providers | Consumers |
|---|---|---|
| `http:<VERB>:<path>` | Laravel route tables, Axum / Actix / Rocket, FastAPI / Flask / Django, Express / Fastify / Hono / NestJS | TypeScript `fetch` / `axios` / `HttpClient` calls |
| `sql:table:<t>`, `sql:col:<t>.<c>` | SQL `CREATE TABLE` / `CREATE VIEW` / `ALTER TABLE` | SQL string literals in Rust, Python and TypeScript / JavaScript |
| `env:<NAME>` | `.env.example`, compose `environment:`, workflow `env:`, Dockerfile `ENV` | `std::env::var` / `env!`, `os.environ` / `os.getenv`, `process.env` / `import.meta.env` |
| `event:<topic>`, `script:<runner>:<name>`, `contract:<name>` | repo rules | repo rules |

Repo-specific bridges live in `.sace/bridges.toml`, matched by a linear prefix scanner (no regular expressions):

```toml
[[rule]]
name = "bus-publish"
languages = ["typescript"]    # optional filter
role = "consumes"             # or "provides"
kind = "event"                # http | sql | env | event | script | contract
prefix = "eventBus.publish("  # or prefixes = [...]; `{method}` expands `methods`
quote = true                  # first string literal (default); false = identifier
```

A malformed rules file is rejected on commit with a diagnostic on the offending rule, and applies no rules. Every symbol a repo rule matches also gets an edge to that rule, so `callers` on a rule lists what it binds.

## Adding to This Document

Whenever a PR introduces a new language adapter, framework extractor, or test-runner heuristic, update the corresponding table above and verify that Ring 0 crates (`sace-model`, `sace-engine`, `sace-store-sqlite`, `sace-git`, `sace-mcp`, `sace-server`) remain free of language-specific parsing logic.
