//! `sace impacted-tests`: the tests SACE's symbol graph says a change can reach, per `sace.toml`
//! suite, as ready-to-run narrowed commands (`--run` runs them).
//!
//! The graph is cached per checkout in `.sace/impact.db`:
//! - ref `base` is the import of the merge base of `HEAD` and `--base` (materialized with Git
//!   plumbing into a scratch directory, never a worktree), rebuilt only when that merge base
//!   moves or the adapter changes;
//! - ref `wt` is `base` plus the working tree's changed files ([`sace_git::sync_from_git`] from the
//!   merge base to the working tree). It is re-synced only when a changed file's content hash
//!   differs from the last run, so an unchanged rerun never starts an adapter.
//!
//! The symbols that sync rewrote seed [`sace_mcp::runner_impact::find_impacted_tests_for_suites`]
//! and the runner port narrows each suite (`cargo nextest run -p <pkg> -E 'test(..)'`). Whatever
//! the graph cannot vouch for fails closed: a changed global input, a changed file no adapter
//! imported, a file the suite's sources mention by path, or a fallback walk runs the suite's FULL
//! command (for Cargo suites: the reverse-dependency closure of the touched crates when every
//! touched file is a crate's Rust source).

use super::{Result, options::Options};
use crate::registry::spawn_adapters_with_layout;
use crate::repo_layout::RepoLayout;
use sace_engine::{CompatClass, LanguageAdapter, ObjectStore, SoundnessMode};
use sace_mcp::repo_config::ResolvedSuite;
use sace_mcp::runner_impact::{
    ImpactTestPlan, find_impacted_tests_for_suites, is_fallback_path, suite_covers,
};
use sace_mcp::test_runner::{
    TestRunSpec, apply_in_suite, cargo_package_of, scope_to_packages, test_runner_kind,
};
use sace_model::{
    ContainerId, Contract, Diagnostic, ProjectedContainer, Snapshot, SymbolId, SymbolVersion,
};
use sace_store_sqlite::SqliteStore;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

/// Cache layout version: bump when the cached graph or state changes shape.
const CACHE_VERSION: u32 = 1;
/// Scratch directory (inside the checkout) holding the cached graph.
const CACHE_DIR: &str = ".sace";
const BASE_REF: &str = "base";
const WORKTREE_REF: &str = "wt";
const AGENT: &str = "sace-impacted-tests";
/// `SQLite` page-cache cap for the cache store.
const STORE_CACHE_CAP: usize = 4096;

/// `sace impacted-tests [path] [--base <ref>] [--suite <name>] [--json] [--run] [--rebuild]`.
pub(super) async fn entry(home: PathBuf, args: Vec<String>) -> ExitCode {
    match tokio::task::spawn_blocking(move || run(&home, &args)).await {
        Ok(Ok(code)) => code,
        Ok(Err(error)) => {
            eprintln!("sace impacted-tests: {error}");
            ExitCode::FAILURE
        }
        Err(error) => {
            eprintln!("sace impacted-tests: {error}");
            ExitCode::FAILURE
        }
    }
}

#[expect(
    clippy::disallowed_methods,
    reason = "the CLI reports its own wall-clock latency to humans; nothing replays it"
)]
fn now() -> Instant {
    Instant::now()
}

fn run(home: &Path, args: &[String]) -> Result<ExitCode> {
    let options = Options::parse(args, &["json", "run", "rebuild"], &["base", "suite"], 1)?;
    let started = now();
    let start = options
        .positional
        .first()
        .map_or_else(std::env::current_dir, |path| Ok(PathBuf::from(*path)))?;
    let root = PathBuf::from(git(&start, &["rev-parse", "--show-toplevel"])?);
    let base = options
        .value("base")
        .map_or_else(|| default_base(&root), str::to_owned);
    if base.starts_with('-') {
        return Err(format!("invalid --base `{base}`").into());
    }
    let merge_base = git(&root, &["merge-base", &base, "HEAD"])?;
    let diff = sace_git::git_changed_files(&root, &merge_base, None)?;
    let changed: BTreeSet<String> = diff
        .added
        .iter()
        .chain(&diff.modified)
        .chain(&diff.deleted)
        .filter(|path| !path.starts_with(&format!("{CACHE_DIR}/")))
        .cloned()
        .collect();
    let suites = load_suites(&root, options.value("suite"))?;
    let mut phases = vec![("git", started.elapsed())];
    let global = changed
        .iter()
        .find(|path| is_fallback_path(path))
        .map(|path| format!("`{path}` is a global test input"));
    let graph = if global.is_some() || changed.is_empty() {
        None
    } else {
        Some(
            Graph::load(home, &root, &merge_base, &diff, options.flag("rebuild"))
                .map_err(|e| e.to_string()),
        )
    };
    let resolved: Vec<ResolvedSuite> = suites.iter().map(|(_, suite)| suite.clone()).collect();
    phases.push(("graph", started.elapsed()));
    let plan = match &graph {
        Some(Ok(graph)) => Some(
            find_impacted_tests_for_suites(
                &graph.store,
                &Conventions,
                &graph.snapshot_id,
                &graph.seeds,
                &graph.seed_containers,
                &resolved,
                Some(&root),
            )
            .map_err(|e| e.to_string())?,
        ),
        _ => None,
    };
    let context = Context {
        root: &root,
        changed: &changed,
        global: global.as_deref(),
        programs: suites
            .iter()
            .flat_map(|(_, suite)| program_dirs(suite))
            .collect(),
        graph: graph.as_ref(),
        plan: plan.as_ref(),
    };
    phases.push(("impact", started.elapsed()));
    let selections: Vec<Selection> = suites
        .iter()
        .filter_map(|(name, suite)| context.select(name, suite).transpose())
        .collect::<Result<_>>()?;
    phases.push(("select", started.elapsed()));
    let report = Report {
        base: &base,
        merge_base: &merge_base,
        changed: &changed,
        graph: graph.as_ref(),
        plan: plan.as_ref(),
        selections: &selections,
        elapsed: started.elapsed(),
        phases: &phases,
    };
    if options.flag("json") {
        println!("{}", serde_json::to_string_pretty(&report.json()?)?);
    } else {
        print!("{}", report.text()?);
    }
    if !options.flag("run") {
        return Ok(ExitCode::SUCCESS);
    }
    for selection in &selections {
        let code = run_selection(&root, selection)?;
        if code != 0 {
            return Ok(ExitCode::from(u8::try_from(code).unwrap_or(1).max(1)));
        }
    }
    Ok(ExitCode::SUCCESS)
}

/// `origin/main` when it exists, else `HEAD` (only the working tree's own changes).
fn default_base(root: &Path) -> String {
    if git(
        root,
        &["rev-parse", "--verify", "--quiet", "origin/main^{commit}"],
    )
    .is_ok()
    {
        "origin/main".to_owned()
    } else {
        "HEAD".to_owned()
    }
}

/// The suites to report: every `sace.toml` `[tests.*]` suite (or only `only`), or, without a
/// `sace.toml`, an implicit `rust` suite for a Cargo checkout.
fn load_suites(root: &Path, only: Option<&str>) -> Result<Vec<(String, ResolvedSuite)>> {
    let layout = RepoLayout::for_import(root)?;
    let mut suites = Vec::new();
    if let Some(config) = layout.config() {
        for name in config.tests.keys() {
            if only.is_some_and(|only| only != name) {
                continue;
            }
            match config.resolve_suite(name, None) {
                Ok(suite) => suites.push((name.clone(), suite)),
                Err(error) => eprintln!("sace impacted-tests: skipping suite `{name}`: {error}"),
            }
        }
    } else if root.join("Cargo.toml").is_file() && only.is_none_or(|only| only == "rust") {
        let nextest = sace_host::resolve_program("cargo-nextest", None).is_some();
        let command: &[&str] = if nextest {
            &["cargo", "nextest", "run", "--workspace"]
        } else {
            &["cargo", "test", "--workspace"]
        };
        suites.push((
            "rust".to_owned(),
            ResolvedSuite {
                name: "rust".to_owned(),
                matches: Vec::new(),
                runner: None,
                narrow: None,
                command: command.iter().map(|a| (*a).to_owned()).collect(),
                cwd: None,
                env: Vec::new(),
            },
        ));
    }
    if suites.is_empty() {
        return Err(match only {
            Some(only) => format!("no test suite `{only}` (see sace.toml [tests.*])"),
            None => "no test suites: declare [tests.<name>] in sace.toml".to_owned(),
        }
        .into());
    }
    Ok(suites)
}

/// The cached graph at the working tree, with the seeds of its changes.
struct Graph {
    store: SqliteStore,
    snapshot_id: String,
    seeds: BTreeSet<SymbolId>,
    seed_containers: BTreeSet<ContainerId>,
    /// `cold` (base imported), `synced` (changed files re-imported) or `hit` (nothing to do).
    cache: &'static str,
}

/// `.sace/impact.json`: what the cached refs were built from.
#[derive(Debug, Default, Serialize, Deserialize, PartialEq, Eq)]
struct CacheState {
    version: u32,
    /// Adapter commands plus the size / mtime of their programs.
    adapters: String,
    base_sha: String,
    /// `(path, blob hash)` of every changed file `wt` holds (`-`: deleted).
    fingerprint: Vec<(String, String)>,
    seeds: BTreeSet<SymbolId>,
    seed_containers: BTreeSet<ContainerId>,
}

impl Graph {
    fn load(
        home: &Path,
        root: &Path,
        merge_base: &str,
        changes: &sace_engine::slice::GitChanges,
        rebuild: bool,
    ) -> Result<Self> {
        let dir = root.join(CACHE_DIR);
        fs::create_dir_all(&dir)?;
        // Self-ignoring, so the cache never shows up as untracked even without a `.gitignore`.
        let ignore = dir.join(".gitignore");
        if !ignore.is_file() {
            fs::write(&ignore, "*\n")?;
        }
        let adapters = adapter_specs(home, root)?;
        let signature = adapter_signature(&adapters);
        let state_path = dir.join("impact.json");
        let mut state: CacheState = fs::read(&state_path)
            .ok()
            .and_then(|bytes| serde_json::from_slice(&bytes).ok())
            .unwrap_or_default();
        let db = dir.join("impact.db");
        let fresh = rebuild
            || state.version != CACHE_VERSION
            || state.adapters != signature
            || state.base_sha != merge_base;
        let mut cache = "hit";
        if fresh {
            remove_db(&db)?;
            state = CacheState {
                version: CACHE_VERSION,
                adapters: signature,
                base_sha: merge_base.to_owned(),
                ..CacheState::default()
            };
        }
        let mut store = SqliteStore::open(&db, STORE_CACHE_CAP)?;
        if store.get_ref(BASE_REF).is_err() {
            import_base(&mut store, &adapters, root, merge_base)?;
            cache = "cold";
            state.fingerprint.clear();
        }
        let fingerprint = fingerprint(root, changes)?;
        if state.fingerprint != fingerprint || store.get_ref(WORKTREE_REF).is_err() {
            if cache == "hit" {
                cache = "synced";
            }
            let layout = RepoLayout::for_import(root)?;
            let adapter = spawn_adapters_with_layout(&adapters, Some(root), &layout)?;
            // `wt` is rebuilt from `base` every time, so it always holds exactly base + changes.
            let _ = store.delete_ref(WORKTREE_REF);
            let report = sace_git::sync_from_git_with_options(
                &mut store,
                adapter.as_ref(),
                root,
                merge_base,
                None,
                WORKTREE_REF,
                Some(BASE_REF),
                sace_git::SyncOptions {
                    allow_clobber: true,
                },
            )?;
            let base = store.get_commit(&store.get_ref(BASE_REF)?)?.snapshot_id;
            state.seed_containers =
                import_changed_containers(&store, &base, &report.snapshot_id, changes)?;
            state.seeds = report.symbols_written;
            state.fingerprint = fingerprint;
            fs::write(&state_path, serde_json::to_vec_pretty(&state)?)?;
        } else if cache != "hit" {
            fs::write(&state_path, serde_json::to_vec_pretty(&state)?)?;
        }
        let snapshot_id = store.get_commit(&store.get_ref(WORKTREE_REF)?)?.snapshot_id;
        Ok(Self {
            store,
            snapshot_id,
            seeds: state.seeds,
            seed_containers: state.seed_containers,
            cache,
        })
    }

    /// Whether the graph holds a container for repo-relative `path`.
    fn holds(&self, path: &str) -> Result<bool> {
        Ok(self
            .store
            .find_container_by_path_in_snapshot(&self.snapshot_id, path)?
            .is_some())
    }
}

/// Remove the cache database and its `SQLite` side files.
fn remove_db(db: &Path) -> Result<()> {
    for suffix in ["", "-wal", "-shm", "-journal"] {
        let mut name = db.as_os_str().to_os_string();
        name.push(suffix);
        match fs::remove_file(PathBuf::from(name)) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(e.into()),
        }
    }
    Ok(())
}

/// Import the tree of `merge_base` as ref `base`: its files are written by `git checkout-index`
/// from a private index into a scratch directory (the checkout, its index and its worktree list
/// are never touched), imported, and removed again.
fn import_base(
    store: &mut SqliteStore,
    adapters: &[(String, Vec<String>)],
    root: &Path,
    merge_base: &str,
) -> Result<()> {
    let scratch = ScratchTree::new(
        root.join(CACHE_DIR)
            .join(format!("tree-{}", std::process::id())),
    )?;
    let index = scratch.dir.with_extension("index");
    let index_arg = format!("--index-output={}", index.display());
    git(root, &["read-tree", &index_arg, merge_base])?;
    let prefix = format!("--prefix={}/", scratch.dir.display());
    let checkout = sace_host::command("git")
        .current_dir(root)
        .env("GIT_INDEX_FILE", &index)
        .args(["checkout-index", "-a", "-f", &prefix])
        .output()?;
    let _ = fs::remove_file(&index);
    if !checkout.status.success() {
        return Err(format!(
            "git checkout-index failed: {}",
            String::from_utf8_lossy(&checkout.stderr).trim()
        )
        .into());
    }
    let layout = RepoLayout::for_import(&scratch.dir)?;
    let adapter = spawn_adapters_with_layout(adapters, Some(&scratch.dir), &layout)?;
    let snapshot = adapter
        .import_repo(&scratch.dir.to_string_lossy())
        .map_err(|e| format!("cannot import the merge base {merge_base}: {e}"))?;
    let snapshot_id = store.put_snapshot(snapshot)?;
    let commit = sace_model::Commit::new(vec![], snapshot_id, AGENT, 0, BTreeSet::new())
        .with_meta(Some(format!("merge base {merge_base}")), None);
    let commit_id = store.put_commit(commit)?;
    store.cas_ref(BASE_REF, None, commit_id)?;
    Ok(())
}

/// A scratch directory removed (recursively, never following links) on drop.
struct ScratchTree {
    dir: PathBuf,
}

impl ScratchTree {
    fn new(dir: PathBuf) -> Result<Self> {
        if dir.exists() {
            fs::remove_dir_all(&dir)?;
        }
        fs::create_dir_all(&dir)?;
        Ok(Self { dir })
    }
}

impl Drop for ScratchTree {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// Containers of changed files whose external imports differ between `base` and `head`: every
/// member of such a file is a seed.
fn import_changed_containers(
    store: &SqliteStore,
    base: &str,
    head: &str,
    changes: &sace_engine::slice::GitChanges,
) -> Result<BTreeSet<ContainerId>> {
    let imports = |snapshot: &str, path: &str| -> Result<Option<(ContainerId, Vec<String>)>> {
        Ok(store
            .list_containers_in_snapshot(snapshot, path)?
            .into_iter()
            .find(|c| c.path_meta == path)
            .map(|c| (c.container_id, c.external_imports)))
    };
    let mut out = BTreeSet::new();
    for path in &changes.modified {
        if let (Some((_, old)), Some((id, new))) = (imports(base, path)?, imports(head, path)?)
            && old != new
        {
            out.insert(id);
        }
    }
    Ok(out)
}

/// `(path, blob hash)` of every changed file (`-` for a deleted one), sorted by path.
fn fingerprint(
    root: &Path,
    changes: &sace_engine::slice::GitChanges,
) -> Result<Vec<(String, String)>> {
    let present: Vec<&String> = changes
        .added
        .iter()
        .chain(&changes.modified)
        .filter(|path| root.join(path).is_file())
        .collect();
    let mut out: Vec<(String, String)> = Vec::new();
    for chunk in present.chunks(256) {
        let mut command = sace_host::command("git");
        command
            .current_dir(root)
            .args(["hash-object", "--"])
            .args(chunk.iter().map(|p| p.as_str()));
        let output = command.output()?;
        if !output.status.success() {
            return Err(format!(
                "git hash-object failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            )
            .into());
        }
        let hashes = String::from_utf8_lossy(&output.stdout);
        out.extend(
            chunk
                .iter()
                .zip(hashes.lines())
                .map(|(path, hash)| ((*path).clone(), hash.trim().to_owned())),
        );
    }
    out.extend(
        changes
            .added
            .iter()
            .chain(&changes.modified)
            .chain(&changes.deleted)
            .filter(|path| !root.join(path).is_file())
            .map(|path| (path.clone(), "-".to_owned())),
    );
    out.sort();
    out.dedup();
    Ok(out)
}

/// Adapters building the cache graph: the Rust sidecar plus the built-in TypeScript and Python
/// adapters.
fn adapter_specs(home: &Path, root: &Path) -> Result<Vec<(String, Vec<String>)>> {
    let rust = rust_adapter(home, root).ok_or(
        "no Rust adapter found: build it (`cargo build --release --manifest-path \
         adapters/rs/Cargo.toml`), install it as ~/.sace/bin/sace-adapter-rs, or set \
         SACE_ADAPTER_RS",
    )?;
    Ok(vec![
        ("rust".to_owned(), vec![rust.to_string_lossy().into_owned()]),
        ("typescript".to_owned(), vec!["builtin".to_owned()]),
        ("python".to_owned(), vec!["builtin".to_owned()]),
    ])
}

/// `SACE_ADAPTER_RS`, `<sace home>/bin/sace-adapter-rs`, `sace-adapter-rs` on `PATH`, or the
/// checkout's own release build.
fn rust_adapter(home: &Path, root: &Path) -> Option<PathBuf> {
    let exe = if cfg!(windows) {
        "sace-adapter-rs.exe"
    } else {
        "sace-adapter-rs"
    };
    std::env::var_os("SACE_ADAPTER_RS")
        .map(PathBuf::from)
        .into_iter()
        .chain([home.join("bin").join(exe)])
        .chain(sace_host::resolve_program("sace-adapter-rs", None))
        .chain([root
            .join("adapters")
            .join("rs")
            .join("target")
            .join("release")
            .join(exe)])
        .find(|path| path.is_file())
}

/// The adapter commands plus the size and modification time of each program, so a rebuilt
/// adapter (whose extraction may differ) invalidates the cached graph.
fn adapter_signature(adapters: &[(String, Vec<String>)]) -> String {
    use std::fmt::Write as _;
    let mut out = format!("sace {}", env!("CARGO_PKG_VERSION"));
    for (language, command) in adapters {
        let _ = write!(out, " | {language}={}", command.join(" "));
        if let Some(meta) = command.first().and_then(|p| fs::metadata(p).ok()) {
            let mtime = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_millis());
            let _ = write!(out, " ({} bytes, {mtime})", meta.len());
        }
    }
    out
}

/// What one run of the command decided.
struct Context<'a> {
    root: &'a Path,
    changed: &'a BTreeSet<String>,
    global: Option<&'a str>,
    /// The `cwd` of every suite that has one: the programs those suites test.
    programs: BTreeSet<String>,
    graph: Option<&'a std::result::Result<Graph, String>>,
    plan: Option<&'a ImpactTestPlan>,
}

/// One suite to run: its (possibly narrowed) command and why.
struct Selection {
    name: String,
    spec: TestRunSpec,
    env: Vec<(String, String)>,
    /// Impacted test names it runs (`None`: the full command or a package-level run).
    tests: Option<Vec<String>>,
    fallback_to_full: bool,
    reason: String,
}

impl Context<'_> {
    /// The run of suite `name`, or `None` when no change reaches it.
    fn select(&self, name: &str, suite: &ResolvedSuite) -> Result<Option<Selection>> {
        let root = Some(self.root);
        let touched: Vec<&String> = self
            .changed
            .iter()
            .filter(|path| suite_covers(suite, path, root))
            .collect();
        let (program, args) = suite
            .command
            .split_first()
            .ok_or_else(|| format!("suite `{name}` has no command"))?;
        let mut spec = TestRunSpec::new(program.clone(), args.to_vec(), None, None);
        spec.cwd.clone_from(&suite.cwd);
        let full = |reason: String| Selection {
            name: name.to_owned(),
            spec: spec.clone(),
            env: suite.env.clone(),
            tests: None,
            fallback_to_full: true,
            reason,
        };
        if let Some(global) = self.global {
            return Ok(Some(full(global.to_owned())));
        }
        let Some(graph) = self.graph else {
            return Ok(None);
        };
        let graph = match graph {
            Ok(graph) => graph,
            Err(error) => {
                return Ok((!touched.is_empty())
                    .then(|| full(format!("the symbol graph is unavailable: {error}"))));
            }
        };
        if let Some(mention) = self.mentioned(suite, graph)? {
            return Ok(Some(full(mention)));
        }
        for path in &touched {
            if self.root.join(path).is_file() && !graph.holds(path)? {
                return Ok(Some(full(format!(
                    "`{path}` is not in the symbol graph (no adapter imports it)"
                ))));
            }
        }
        let Some(plan) = self.plan else {
            return Ok(None);
        };
        let own = ImpactTestPlan {
            tests: plan
                .tests
                .iter()
                .filter(|t| suite.matches.is_empty() || suite_covers(suite, &t.path, root))
                .cloned()
                .collect(),
            ..plan.clone()
        };
        if plan.fallback_to_full {
            let reason = plan
                .fallback_reason
                .clone()
                .unwrap_or_else(|| "the impact walk fell back".to_owned());
            if touched.is_empty() && own.tests.is_empty() {
                return Ok(None);
            }
            if let Some(scoped) = self.crate_closure(&spec, &touched)? {
                return Ok(Some(Selection {
                    reason: format!(
                        "{reason}; running the reverse-dependency closure of the touched crates"
                    ),
                    spec: scoped,
                    fallback_to_full: false,
                    ..full(String::new())
                }));
            }
            return Ok(Some(full(reason)));
        }
        if own.tests.is_empty() {
            return Ok(None);
        }
        let (narrowed, run) = apply_in_suite(spec.clone(), &own, root, Some(suite));
        let note = run.note.unwrap_or_default();
        let note = note.strip_prefix("impacted_only: ").unwrap_or(&note);
        Ok(Some(Selection {
            fallback_to_full: run.tests.is_none(),
            tests: run.tests,
            reason: note.to_owned(),
            spec: narrowed,
            ..full(String::new())
        }))
    }

    /// A reason when a source this suite covers names a changed file it does not cover (by
    /// path or file name, or by the directory of the suite testing it): such a file is read or
    /// launched at test time (`include_str!`, fixtures, sidecar programs), outside the graph.
    fn mentioned(&self, suite: &ResolvedSuite, graph: &Graph) -> Result<Option<String>> {
        let root = Some(self.root);
        let mut patterns = BTreeSet::new();
        for path in self.changed {
            patterns.insert(path.clone());
            let parts: Vec<&str> = path.split('/').collect();
            if suite_covers(suite, path, root) {
                // `../sace-mcp/src/lib.rs` from a sibling crate.
                if parts.len() >= 4 {
                    patterns.insert(parts[1..].join("/"));
                }
                continue;
            }
            // A bare file name names data (fixtures, docs, assets); source files the graph
            // holds are named by path, and their bare names (`main.rs`) are everywhere.
            if let Some(file) = parts.last().filter(|f| f.contains('.'))
                && !graph.holds(path)?
            {
                patterns.insert((*file).to_owned());
            }
            // Another suite's directory is a program this suite's tests may launch (a sidecar).
            patterns.extend(
                self.programs
                    .iter()
                    .filter(|dir| path.starts_with(&format!("{dir}/")))
                    .cloned(),
            );
        }
        let mut command = sace_host::command("git");
        command.current_dir(self.root).args([
            "grep",
            "-I",
            "-o",
            "-F",
            "--untracked",
            "--full-name",
        ]);
        for pattern in &patterns {
            command.arg("-e").arg(pattern);
        }
        command.arg("--");
        if suite.matches.is_empty() {
            command.arg(format!(
                ":(glob){}",
                suite.cwd.as_deref().map_or_else(
                    || "**".to_owned(),
                    |cwd| format!("{}/**", cwd.trim_end_matches('/'))
                )
            ));
        } else {
            command.args(suite.matches.iter().map(|glob| format!(":(glob){glob}")));
        }
        command.args(
            self.changed
                .iter()
                .filter(|path| suite_covers(suite, path, root))
                .map(|path| format!(":(exclude,literal){path}")),
        );
        let output = command.output()?;
        // 1: no match.
        if output.status.code() == Some(1) {
            return Ok(None);
        }
        if !output.status.success() {
            return Err(format!(
                "git grep failed: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            )
            .into());
        }
        let hit = String::from_utf8_lossy(&output.stdout);
        Ok(hit.lines().next().map(|line| {
            let (file, text) = line.split_once(':').unwrap_or((line, ""));
            format!("`{file}` names `{text}`, a changed path outside the symbol graph")
        }))
    }

    /// `spec` scoped to the touched crates and every workspace crate depending on them, when
    /// it is an unscoped Cargo workspace run and every touched file belongs to a crate.
    fn crate_closure(
        &self,
        spec: &TestRunSpec,
        touched: &[&String],
    ) -> Result<Option<TestRunSpec>> {
        if !matches!(test_runner_kind(spec), Some("nextest" | "cargo")) || touched.is_empty() {
            return Ok(None);
        }
        let mut packages = BTreeSet::new();
        for path in touched {
            if Path::new(path.as_str())
                .extension()
                .is_none_or(|ext| ext != "rs")
            {
                return Ok(None);
            }
            match cargo_package_of(self.root, path) {
                Some(package) => packages.insert(package),
                None => return Ok(None),
            };
        }
        let closure = reverse_dependency_closure(self.root, &packages)?;
        Ok(scope_to_packages(spec, &closure))
    }
}

/// Directories holding a program `suite` tests (a sidecar other suites may launch): its `cwd`
/// and the literal prefix of each `match` glob, when two or more segments deep (`adapters/py`,
/// never `crates`).
fn program_dirs(suite: &ResolvedSuite) -> Vec<String> {
    let globs = suite.matches.iter().map(|glob| {
        glob.split('/')
            .take_while(|part| !part.contains(['*', '?', '[', '{']))
            .collect::<Vec<_>>()
    });
    let cwd = suite
        .cwd
        .iter()
        .map(|cwd| cwd.trim_end_matches('/').split('/').collect::<Vec<_>>());
    cwd.chain(globs)
        .filter(|parts| parts.len() >= 2 && !parts.iter().any(|p| p.is_empty() || *p == "."))
        .map(|parts| parts.join("/"))
        .collect()
}

/// `packages` plus every workspace member depending on one of them (normal, dev or build
/// dependency), transitively, from `cargo metadata --no-deps`.
fn reverse_dependency_closure(
    root: &Path,
    packages: &BTreeSet<String>,
) -> Result<BTreeSet<String>> {
    let output = sace_host::program_command("cargo", None)
        .current_dir(root)
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "cargo metadata failed: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    let metadata: Value = serde_json::from_slice(&output.stdout)?;
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let members = metadata["packages"].as_array().cloned().unwrap_or_default();
    for package in &members {
        let Some(name) = package["name"].as_str() else {
            continue;
        };
        for dependency in package["dependencies"].as_array().into_iter().flatten() {
            if let Some(dep) = dependency["name"].as_str() {
                dependents
                    .entry(dep.to_owned())
                    .or_default()
                    .insert(name.to_owned());
            }
        }
    }
    let mut closure = packages.clone();
    let mut queue: Vec<String> = packages.iter().cloned().collect();
    while let Some(package) = queue.pop() {
        for dependent in dependents.get(&package).into_iter().flatten() {
            if closure.insert(dependent.clone()) {
                queue.push(dependent.clone());
            }
        }
    }
    Ok(closure)
}

/// Run one selection in its working directory, streaming its output; its exit code.
fn run_selection(root: &Path, selection: &Selection) -> Result<i32> {
    let dir = selection
        .spec
        .cwd
        .as_deref()
        .map_or_else(|| root.to_path_buf(), |cwd| root.join(cwd));
    println!(
        "\n==> [{}] {}",
        selection.name,
        shell_words(&selection.spec)
    );
    let status = sace_host::program_command(&selection.spec.command, None)
        .args(&selection.spec.args)
        .envs(selection.env.iter().map(|(k, v)| (k, v)))
        .current_dir(sace_host::plain_path(&dir))
        .status()
        .map_err(|e| format!("cannot start `{}`: {e}", selection.spec.command))?;
    Ok(status.code().unwrap_or(1))
}

/// `spec` as one copy-pasteable shell line.
fn shell_words(spec: &TestRunSpec) -> String {
    std::iter::once(&spec.command)
        .chain(&spec.args)
        .map(|word| {
            if !word.is_empty()
                && word
                    .chars()
                    .all(|c| c.is_ascii_alphanumeric() || "-_./=:+@,".contains(c))
            {
                word.clone()
            } else {
                format!("'{}'", word.replace('\'', r"'\''"))
            }
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The command's output.
struct Report<'a> {
    base: &'a str,
    merge_base: &'a str,
    changed: &'a BTreeSet<String>,
    graph: Option<&'a std::result::Result<Graph, String>>,
    plan: Option<&'a ImpactTestPlan>,
    selections: &'a [Selection],
    elapsed: Duration,
    /// Cumulative elapsed time at the end of each phase.
    phases: &'a [(&'static str, Duration)],
}

impl Report<'_> {
    /// `path::name` of every changed symbol.
    fn changed_symbols(&self) -> Result<Vec<String>> {
        let Some(Ok(graph)) = self.graph else {
            return Ok(Vec::new());
        };
        let symbols = graph
            .store
            .get_symbols_in_snapshot(&graph.snapshot_id, &graph.seeds)?;
        let containers: BTreeSet<ContainerId> =
            symbols.values().map(|s| s.container_id.clone()).collect();
        let paths = graph
            .store
            .get_containers_in_snapshot(&graph.snapshot_id, &containers)?;
        let mut out: Vec<String> = symbols
            .values()
            .map(|s| {
                let path = paths
                    .get(&s.container_id)
                    .map_or(s.container_id.as_str(), |c| c.path_meta.as_str());
                let gone = if s.alive { "" } else { " (deleted)" };
                format!("{path}::{}{gone}", s.display_name)
            })
            .collect();
        out.sort();
        Ok(out)
    }

    fn fallback(&self) -> (bool, Option<String>) {
        let full = self.selections.iter().find(|s| s.fallback_to_full);
        (
            full.is_some(),
            full.map(|s| format!("{}: {}", s.name, s.reason)),
        )
    }

    fn json(&self) -> Result<Value> {
        let (fallback, reason) = self.fallback();
        let command = match self.selections {
            [only] => json!(shell_words(&only.spec)),
            _ => Value::Null,
        };
        let suites: Vec<Value> = self
            .selections
            .iter()
            .map(|s| {
                json!({
                    "name": s.name,
                    "command": shell_words(&s.spec),
                    "argv": std::iter::once(&s.spec.command).chain(&s.spec.args).collect::<Vec<_>>(),
                    "cwd": s.spec.cwd,
                    "tests": s.tests,
                    "fallback_to_full": s.fallback_to_full,
                    "reason": s.reason,
                })
            })
            .collect();
        let (cache, graph_error) = match self.graph {
            Some(Ok(graph)) => (Some(graph.cache), None),
            Some(Err(error)) => (None, Some(error.clone())),
            None => (None, None),
        };
        Ok(json!({
            "base": self.base,
            "merge_base": self.merge_base,
            "changed_files": self.changed,
            "changed_symbols": self.changed_symbols()?,
            "impacted_tests": self.plan.map(|p| &p.tests),
            "visited_symbols": self.plan.map(|p| p.visited_symbols),
            "fallback_to_full": fallback,
            "fallback_reason": reason,
            "command": command,
            "suites": suites,
            "cache": cache,
            "graph_error": graph_error,
            "elapsed_ms": millis(self.elapsed),
            "phase_end_ms": self
                .phases
                .iter()
                .map(|(name, at)| (*name, millis(*at)))
                .collect::<BTreeMap<_, _>>(),
        }))
    }

    fn text(&self) -> Result<String> {
        use std::fmt::Write as _;
        let mut out = String::new();
        let short = self.merge_base.get(..10).unwrap_or(self.merge_base);
        let cache = match self.graph {
            Some(Ok(graph)) => format!(", graph {}", graph.cache),
            Some(Err(_)) => ", graph unavailable".to_owned(),
            None => String::new(),
        };
        let symbols = self.changed_symbols()?;
        let _ = writeln!(
            out,
            "sace impacted-tests: {} changed file(s), {} changed symbol(s) vs {} ({short}){cache} \
             in {:.2}s",
            self.changed.len(),
            symbols.len(),
            self.base,
            self.elapsed.as_secs_f64()
        );
        for path in self.changed {
            let _ = writeln!(out, "  changed  {path}");
        }
        for symbol in &symbols {
            let _ = writeln!(out, "  symbol   {symbol}");
        }
        if let Some(plan) = self.plan {
            let _ = writeln!(
                out,
                "  impact   {} test symbol(s), {} symbol(s) visited",
                plan.tests.len(),
                plan.visited_symbols
            );
        }
        if self.selections.is_empty() {
            let _ = writeln!(out, "no suite is impacted: nothing to run");
        }
        for s in self.selections {
            let what = match (&s.tests, s.fallback_to_full) {
                (Some(tests), _) => format!("{} impacted test(s)", tests.len()),
                (None, true) => "FULL suite".to_owned(),
                (None, false) => "impacted crates".to_owned(),
            };
            let _ = writeln!(out, "[{}] {what}: {}", s.name, s.reason);
            let cwd = s
                .spec
                .cwd
                .as_deref()
                .map_or_else(String::new, |cwd| format!("(cd {cwd} && "));
            let close = if cwd.is_empty() { "" } else { ")" };
            let _ = writeln!(out, "  {cwd}{}{close}", shell_words(&s.spec));
        }
        Ok(out)
    }
}

fn millis(duration: Duration) -> u64 {
    u64::try_from(duration.as_millis()).unwrap_or(u64::MAX)
}

/// Run `git args` in `dir`; its trimmed stdout.
fn git(dir: &Path, args: &[&str]) -> Result<String> {
    let output = sace_host::command("git")
        .current_dir(sace_host::plain_path(dir))
        .args(args)
        .output()?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout).trim().to_owned())
    } else {
        Err(format!(
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into())
    }
}

/// Test-identity conventions of the cached graph's languages, answered without a running
/// sidecar ([`sace_adapter_stdio::conventions`]): a cache hit plans without starting one.
struct Conventions;

const PROBE_LANGUAGES: [&str; 4] = ["rust", "typescript", "python", "quint"];

impl LanguageAdapter for Conventions {
    fn language(&self) -> &'static str {
        "polyglot"
    }
    fn soundness_mode(&self) -> SoundnessMode {
        SoundnessMode::DynamicPartial
    }
    fn compute_derived_writes(
        &self,
        _: &Snapshot,
        _: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        BTreeMap::new()
    }
    fn classify_compat(&self, _: &Contract, _: &Contract) -> CompatClass {
        CompatClass::Unknown
    }
    fn impacted(&self, _: &Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
        BTreeSet::new()
    }
    fn validate_scoped(
        &self,
        _: &Snapshot,
        _: &BTreeSet<SymbolId>,
    ) -> std::result::Result<(), Vec<Diagnostic>> {
        Ok(())
    }
    fn project_container(
        &self,
        _: &Snapshot,
        _: &ContainerId,
    ) -> std::result::Result<ProjectedContainer, String> {
        Err("the impact cache never projects".into())
    }
    fn is_public(&self, symbol: &SymbolVersion) -> bool {
        sace_adapter_stdio::conventions::for_language(&symbol.language).is_public(symbol)
    }
    fn is_test(&self, symbol: &SymbolVersion) -> bool {
        sace_adapter_stdio::conventions::for_language(&symbol.language).is_test(symbol)
    }
    fn skipped_test_markers(&self, symbol: &SymbolVersion) -> usize {
        sace_adapter_stdio::conventions::for_language(&symbol.language).skipped_test_markers(symbol)
    }
    fn test_probe_markers(&self) -> Vec<String> {
        PROBE_LANGUAGES
            .iter()
            .flat_map(|language| {
                sace_adapter_stdio::conventions::for_language(language).test_probe_markers()
            })
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::{Conventions, load_suites, program_dirs, shell_words};
    use sace_engine::LanguageAdapter;
    use sace_mcp::repo_config::RepoConfig;
    use sace_mcp::repo_config::ResolvedSuite;
    use sace_mcp::test_runner::TestRunSpec;
    use std::collections::BTreeSet;
    use std::path::Path;

    fn repo_root() -> &'static Path {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .unwrap()
    }

    /// Every file Git tracks in this checkout.
    fn tracked_files(root: &Path) -> BTreeSet<String> {
        let out = sace_host::command("git")
            .current_dir(root)
            .args(["ls-files", "-z"])
            .output()
            .unwrap();
        assert!(out.status.success());
        String::from_utf8(out.stdout)
            .unwrap()
            .split('\0')
            .filter(|p| !p.is_empty())
            .map(str::to_owned)
            .collect()
    }

    #[test]
    fn the_repos_own_sace_toml_parses_names_real_paths_and_matches_files() {
        let root = repo_root();
        let text = std::fs::read_to_string(root.join("sace.toml")).unwrap();
        let config = RepoConfig::parse(&text).unwrap();
        let files = tracked_files(root);
        assert_eq!(config.dangling_paths(&files), []);
        assert!(config.tests.contains_key("rust"), "{config:?}");
        for (name, suite) in &config.tests {
            for glob in &suite.matches {
                let pattern = sace_adapter_text::pattern::Pattern::parse(glob).unwrap();
                assert!(
                    files.iter().any(|f| pattern.matches(f)),
                    "suite `{name}` glob `{glob}` matches no tracked file"
                );
            }
        }
        let suites = load_suites(root, Some("rust")).unwrap();
        assert_eq!(
            suites[0].1.command,
            ["cargo", "nextest", "run", "--workspace"]
        );
        assert_eq!(
            sace_mcp::test_runner::test_runner_kind(&TestRunSpec::new(
                "cargo",
                suites[0].1.command[1..].to_vec(),
                None,
                None
            )),
            Some("nextest")
        );
        assert!(load_suites(root, Some("no-such-suite")).is_err());
    }

    #[test]
    fn program_dirs_are_suite_dirs_two_segments_deep() {
        let suite = |cwd: Option<&str>, matches: &[&str]| ResolvedSuite {
            name: "s".into(),
            matches: matches.iter().map(|m| (*m).to_owned()).collect(),
            runner: None,
            narrow: None,
            command: vec!["x".into()],
            cwd: cwd.map(str::to_owned),
            env: Vec::new(),
        };
        assert_eq!(
            program_dirs(&suite(
                None,
                &["adapters/py/**", "crates/**/*.rs", "models/**/*.qnt"]
            )),
            ["adapters/py"]
        );
        assert_eq!(
            program_dirs(&suite(Some("adapters/ts/"), &["adapters/ts/src/*.ts"])),
            ["adapters/ts", "adapters/ts/src"]
        );
        assert!(program_dirs(&suite(Some("."), &["*.py"])).is_empty());
    }

    #[test]
    fn shell_words_quote_only_what_needs_it() {
        let spec = TestRunSpec::new(
            "cargo",
            [
                "nextest",
                "run",
                "-p",
                "sace-mcp",
                "-E",
                "test(/^(.*::)?(a|b)$/)",
                "it's",
            ]
            .map(String::from)
            .to_vec(),
            None,
            None,
        );
        assert_eq!(
            shell_words(&spec),
            r"cargo nextest run -p sace-mcp -E 'test(/^(.*::)?(a|b)$/)' 'it'\''s'"
        );
    }

    #[test]
    fn conventions_probe_every_cached_language() {
        let markers = Conventions.test_probe_markers();
        assert!(!markers.is_empty());
        assert!(markers.iter().any(|m| m.contains("test")), "{markers:?}");
    }
}
