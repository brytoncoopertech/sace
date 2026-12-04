# Repo facts: `sace.toml`

A repository may commit a `sace.toml` at its root to record what SACE would otherwise guess about
its layout: where a TypeScript workspace lives, which extra files the text adapter imports, which
paths no adapter should import, the commands that run each test suite, and the Git branch the
bridge follows. It is optional: without it, auto-detection works exactly as before.

## Rules

1. **Optional and sparse.** Write only the overrides and globs where detection is wrong or
   ambiguous. An empty file, or none, changes nothing.
2. **Validated on commit.** `sace.toml` is an ordinary container in the graph (the built-in
   `config` adapter imports it, so register `--adapter config=builtin`). Edit it through a SACE
   transaction like any file. The `commit` tool refuses a commit that:
   - creates or edits `sace.toml` so that it is invalid or names a path the result does not hold;
   - leaves an unedited `sace.toml` naming a path the commit removed (for example renaming
     `frontend/` while `[[adapters]] root = "frontend"`).

   The refusal names every bad key (`config_issues` in the result), and the transaction stays
   open, so fix `sace.toml` in the same transaction and commit again. An import whose `sace.toml`
   is invalid, stale, or not imported by any adapter is refused the same way.
3. **The snapshot is the source of truth.** SACE reads `sace.toml` from the graph (the head of
   `main` when a repo opens, or the tx or ref a tool targets). See the policy section below for
   the server root fallback when a snapshot has no `sace.toml`.
4. **Repo facts only.** Tokens, passwords, keys, ports, worker or memory limits, and absolute paths
   are refused. A value each machine must provide is named in `requires_local` and set in that
   machine's `local.toml` (see below).

## Schema

```toml
[repo]
exclude = ["frontend/vendor/**"]        # globs no adapter imports

[[adapters]]                            # layout facts for a REGISTERED adapter (commands stay in the registry)
lang = "typescript"
root = "frontend"                       # resolve from this directory instead of walking up from each file
project = "frontend/tsconfig.base.json" # the tsconfig whose compilerOptions / paths apply
include = ["frontend/**"]               # optional: import only these paths
exclude = ["**/*.gen.ts"]               # optional: never import these paths

[[adapters]]
lang = "text"
include = ["**/*.ps1", "**/*.psm1"]     # for the built-in text adapter, ADDED to its patterns

# The same entries can instead be written as one table per language (not both forms in one file):
# [adapters.typescript]
# checker = "tsc"                       # built-in TypeScript only: "auto" (default), "tsgo" or "tsc"

[tests.backend]                         # one table per suite
command = ["python", "-m", "pytest"]    # program, then arguments (no shell)
cwd = "backend/django"                  # working directory in the run_tests sandbox
match = ["backend/django/**/test_*.py"] # the test files this suite runs
env = { DJANGO_ENV = "local_test" }
requires_local = ["DJANGO_LOCAL_TEST_PG_PORT"]  # each machine provides it; never committed

[codegen.tokens]
command = "python3"
args = ["assets/design-tokens/build_tokens.py"]
allowed_output_paths = ["assets/design-tokens/tokens.*"]
timeout_ms = 60_000

[sandbox]
reuse = ["frontend/node_modules"]       # host dirs run_tests relies on (see below)

[bridges.git]                           # defaults for git pull / git status / export_pr
remote = "origin"
branch = "master"
tracking_ref = "origin-main"
forge = "github"                        # optional: github, gitlab, bitbucket, azure-devops or none
forge_host = "ghe.corp.internal:8443"   # optional: the forge's web host when it differs from the remote's
```

Paths are repo-relative with `/` separators on every OS. Globs use the text adapter's syntax: `*`
(within a segment), `?`, `**` (any depth); a glob without `/` matches the file name. Only strings,
booleans, arrays and tables are accepted, with an unsigned decimal integer for `codegen.<name>.timeout_ms`.
Unknown keys are refused with the list of valid ones.

### What each section does

| Section | Effect |
|---|---|
| `[repo] exclude` | The router imports no path these globs match, for every adapter it routes. Containers a sidecar imported there are dropped with their symbols and the edges into them, and no container can be created there. |
| `[[adapters]] root` / `project` | Passed to that adapter's sidecar as absolute `SACE_ADAPTER_ROOT` / `SACE_ADAPTER_PROJECT`. The TypeScript adapter then reads `compilerOptions` and `paths` from that project (default: the root's `tsconfig.base.json`, then `tsconfig.json`) instead of the nearest tsconfig it finds by walking up, and its type-check overlay stops being rebuilt per directory. Both must name something in the graph, so a commit that removes them is refused. |
| `[[adapters]] include` / `exclude` | Scope that adapter's imports. For `lang = "text"`, `include` adds patterns to the registered `text=builtin` adapter. |
| `[adapters.typescript] checker` | Which compiler the built-in TypeScript adapter (`typescript=builtin`) validates with. `auto` (default) prefers `tsgo` (project-local, then `PATH`), checking in place through its warm `tsgo --lsp`, even when the project also installs `tsc`, and falls back to `tsc` only when no `tsgo` is installed. `tsgo` never falls back. `tsc` never runs `tsgo`: use it when the project's pinned compiler must win (#221) or its pinned `tsgo` preview is broken. Any other value, or `checker` on another language, is refused. |
| `[tests.<name>]` | `run_tests(suite: "<name>")` runs `command` (plus any `args`) in `cwd` with `env` and the machine's local values. Explicit `match` globs scope file-based narrowing and bypass discovery guards. `find_impacted_tests` adds `suites` (impacted test files grouped by suite, with each suite's command) and `unmatched_tests`. |
| `[codegen.<name>]` | `run_codegen(tx_id, name)` runs the generator listed in the transaction's committed base and stages captured outputs in the open transaction. |
| `[sandbox] reuse` | `run_tests` already links every untouched host directory into its sandbox, so this is a readiness contract: `doctor --runtime` and `repo config check` warn when a listed directory is missing from the host checkout. |
| `[bridges.git]` | Defaults for REST `git/pull` and `git/status` (and the CLI that calls them) and the MCP `pull_from_git` tool, for the fields a request omits. `export_pr` (MCP, REST `git/pr` and `sace pr`) always uses them: it fetches `branch` from `remote`, cuts and targets its PRs at that branch, and refreshes `tracking_ref`. |
| `[bridges.git] forge` / `forge_host` | Which forge hosts the remote. `forge` is `github` (GitHub and GitHub Enterprise), `gitlab`, `bitbucket`, `azure-devops` or `none`; when it is absent SACE detects `github.*`, `gitlab.*`, `bitbucket.*`, `dev.azure.com` and `*.visualstudio.com` from the remote URL and treats any other host as `none`. `forge_host` (`host[:port]`, no scheme or credentials) replaces the remote's host in forge URLs, for example when the SSH host is not the web host. `export_pr` opens and updates PRs through `gh` (GitHub) or `glab` (GitLab); Bitbucket, Azure DevOps and `none` get a compare link (when the forge has one) and manual steps, and the push still succeeds. Neither setting changes export branch names. |

Each generator declares an executable and its argument array. SACE starts it directly with the
test runner's scrubbed environment and process-group timeout. The default timeout is 60,000 ms,
and configured values are clamped to 1,000–300,000 ms. Commands run on a private projection of the
transaction with no host checkout scaffold or machine-local suite values. Use generators that
can run from the files present in the snapshot.

`allowed_output_paths` is required and must contain at least one scoped repository-relative glob.
Wildcard-only patterns, absolute paths, and `..` segments are rejected. Only allowed additions and
edits are imported through the language adapters. A failed process, a file write outside the
allowlist (including edits to `sace.toml`), a deletion, or a link causes the run to stage nothing.
The caller commits successful changes with the usual `commit` tool.

An `[[adapters]]` entry for a language the repo has no registered adapter for does nothing;
`repo config check` and `doctor --runtime` warn about it.

**Not configurable:** there is no line-ending policy (`[repo] eol` is refused): SACE keeps each
file's own line endings on import and export (#151). `sace up` does not write a draft; write one
by hand and check it with `sace-server repo config check <file>`.

A commit that changes `[repo]` or `[[adapters]]` takes effect for the repo's live adapters the
next time its handle opens (a server restart) and for the background Git sync on its next run;
the commit check and the test map read the live snapshot every time.



## Repository write policy

A repository can use `[policy]` in `sace.toml` to enforce rules on staged writes and commits.
SACE reads the current target snapshot's configuration. A checkout's root configuration is
used when the snapshot has no `sace.toml`. The default policy has no repository rules.

~~~toml
[policy]
protected_paths = [".github/workflows/**", "deny.toml", "sace.toml"]
deny_delete_symbol_kinds = ["test"]
deny_test_weakening = true

[[policy.forbid_import]]
id = "engine-storage-boundary"
from = ["crates/sace-engine/**"]
to = ["rusqlite", "zstd"]

[[policy.forbid_pattern]]
id = "engine-production-patterns"
paths = ["crates/sace-engine/src/**"]
exclude = ["**/tests/**", "**/tests.rs"]
patterns = [".unwrap()", "todo!()"]
~~~

- Policy globs match the whole repository-relative path. `*` and `?` stay within a component.
  A complete `**` component matches zero or more components. Parent traversal is invalid.
- A token's deny list takes precedence over its allow list, including for administrators.
  A non-empty allow list must match every changed path. Moving a symbol or container checks
  the source and destination.
- Protected paths require an administrator or a token explicitly granted protected-path access.
  Deleting a protected symbol kind requires both privileges. Kind matching ignores ASCII case.
  Changing an active policy in `sace.toml` requires administrator access.
- Test weakening checks existing test edits for newly added skip or expected-failure markers
  and empty executable bodies.
- Import rules match forbidden prefixes in container imports and dependency references.
  Pattern rules match literal text in live staged bodies. Each rule ID must be non-empty and
  unique within the policy.
- A denial identifies the rule, path, optional symbol, and a fix hint. A denied commit leaves
  the transaction open for correction. A denied operation in a staging batch rolls back the batch.

## Impact-scoped test suites

`run_tests(suite: "frontend", tx_id: ?, impacted_only: true)` uses the suite's working
directory and repo-relative `match` globs. For custom discovery, set `match` to cover
every file the suite can run. Explicit globs scope file-based narrowing and turn off the discovery guards. Name- and module-based runners retain convention-owned tests outside these globs. The command receives paths relative to its working directory.
SACE recognizes Cargo, cargo-nextest, pytest, Node, PHPUnit, Go, SwiftPM, Xcode, Gradle, Quint,
Vitest, Nx, Bun, Jest, Deno and Playwright. When a suite has runner configuration with opaque
discovery rules, use complete `match` globs to enable narrowing. Rust tests are always the
test-attributed functions the adapter classifies, so a Rust suite may match its whole source tree
(`crates/**/*.rs`) without turning library code into opaque tests.

`cargo nextest run` is narrowed with ONE anchored filterset,
`-E 'test(/^(.*::)?(name_a|name_b)$/)'` (top-level and module-nested tests, never `name_a_x`) and
`--no-tests=warn`. When the command selects the whole workspace (`--workspace` / `--all`, no
`-p` / `--exclude` / target flags) and every impacted test maps to a workspace package, the
workspace flag is replaced by `-p <pkg>` for each, so untouched crates are never built. A caller
that already selects tests (`-E`, a name filter, filters after `--`) runs the full command.

Locally, `sace impacted-tests [--base <ref>] [--suite <name>] [--json] [--run]` prints (or runs)
every suite narrowed to the changes since the merge base with `--base` (default `origin/main`),
from a symbol graph cached in `.sace/impact.db`. It fails closed per suite: a changed global
input, a changed file no adapter imports, or a changed path the suite's sources name runs the
suite's full command, and a Cargo suite whose impact walk falls back runs the reverse-dependency
closure of the touched crates instead of the whole workspace.

Set `runner` to a registered runner name when the suite uses a wrapper that transparently forwards runner flags:

```toml
[tests.frontend]
command = ["./tools/test-wrapper"]
cwd = "frontend"
match = ["frontend/unit/**/*.ts"]
runner = "vitest"
```

Supply an argument template for a runner with a custom CLI. `files = "{files}"`
expands to one relative path argument per impacted file. The optional `names` list
contains literal arguments and one `{names_regex}` argument, expanded to escaped test
names separated by `|`. If some test names are unavailable, SACE selects entire files.
The wrapper must accept those file arguments and preserve the suite's own selectors.

```toml
[tests.custom]
command = ["./tools/custom-test"]
match = ["qa/**/*.test"]
narrow = { files = "{files}", names = ["-t", "{names_regex}"] }
```

A requested impact run reports `impact_selection` as `narrowed` or `full_run`.
`impact_note` gives the reason. A full run keeps the caller's original selection.

## Per-machine values: `local.toml`

Each server keeps one per repo in its data dir: `<data-dir>/<repo_id>.local.toml`. It is never in
the checkout and never committed. It holds test-scoped machine values (ports, a local database
password): every suite run receives them, and suites run code agents can edit (or stage), so
anything here is readable by any agent with the `Commit` role. Never put server credentials
(`SACE_*` tokens, a GitHub token) in it.

```toml
[env]                                   # handed to every suite run; satisfies requires_local
DJANGO_LOCAL_TEST_PG_PORT = "5434"

[tests.backend]                         # field-by-field overrides of the committed suite
command = ["venv_django/Scripts/python.exe", "-m", "pytest", "--reuse-db"]

[bridges.git]
remote = "upstream"
```

It accepts `[env]`, `[tests.<name>]` (`command`, `cwd`, `match`, `env`, `runner`, `narrow`; a suite that exists only
locally must set `command`) and `[bridges.git]`. It refuses `[repo]` and `[[adapters]]`: they change
the graph, and every machine must import the same snapshot. A `requires_local` value comes only
from this file, never from the server's own environment: a suite can be staged in an uncommitted
transaction, and reading host variables for it would hand the run the server's credentials. The
file is read on each `run_tests(suite)` call, so edits apply without a restart. The background Git
sync fetches `[bridges.git] remote` only when the checkout already configures a remote of that
name.

## Checking a draft

```bash
# Syntax and schema only
sace-server repo config check sace.toml

# Also against a registered repo: paths in its `main` snapshot, its local.toml, its adapters and
# the host checkout (sandbox.reuse)
sace-server repo config check sace.toml --data-dir ~/.sace/data --id myrepo

# Validate a local.toml draft for that repo
sace-server repo config check my.local.toml --local --data-dir ~/.sace/data --id myrepo

# What the repo uses now (read from `main`, plus local.toml)
sace-server repo config show --data-dir ~/.sace/data --id myrepo
```

Each prints `{ "config", "local", "errors", "warnings" }` and exits `1` when `errors` is not empty.
`doctor --runtime --data-dir ...` runs the same check as its `repo_config` line.

## Example: TypeScript in a subdirectory plus Django

A Git repo with an Nx/bun workspace in `frontend/` (its `paths` in `frontend/tsconfig.base.json`),
a Django backend in `backend/django` with its own virtualenv, PowerShell tooling, and `master` as
the GitHub branch:

```toml
# sace.toml: only what auto-detection cannot know.

[[adapters]]
lang = "typescript"
root = "frontend"
project = "frontend/tsconfig.base.json"

[[adapters]]
lang = "text"
include = ["**/*.ps1", "**/*.psm1"]

[tests.frontend]
command = ["bun", "test"]
cwd = "frontend"
match = ["frontend/**/*.test.ts", "frontend/**/*.test.tsx", "frontend/**/*.spec.ts", "frontend/**/*.spec.tsx"]

[tests.backend]
command = ["python", "-m", "pytest", "--reuse-db"]
cwd = "backend/django"
match = ["backend/django/**/test_*.py", "backend/django/**/tests.py", "backend/django/**/tests/*.py"]
env = { DJANGO_ENV = "local_test" }
requires_local = ["DJANGO_LOCAL_TEST_PG_PORT"]

[sandbox]
reuse = ["frontend/node_modules", "backend/django/venv_django"]

[bridges.git]
branch = "master"
```

On a Windows machine, `<data-dir>/<repo_id>.local.toml` then supplies the test database port and
the virtualenv's interpreter:

```toml
[env]
DJANGO_LOCAL_TEST_PG_PORT = "5434"

[tests.backend]
command = ["venv_django/Scripts/python.exe", "-m", "pytest", "--reuse-db"]
```
