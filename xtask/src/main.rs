//! `cargo xtask` — pure-Rust, std-only automation for the SACE repository.
//!
//! ```text
//! cargo xtask ci [--all-adapters] [--quint] [--skip-lean] [--skip-ts]
//! cargo xtask test [--fast | --impacted [--base <ref>] [--suite <name>] | --bench | --full]
//! cargo xtask check-sorry                                # fail on `sorry`/`admit`/`axiom` in proofs/
//! cargo xtask check-harness                              # fail on unit tests in `test = false` crates
//! cargo xtask check-clippy-config                        # per-crate clippy.toml must include the root
//! cargo xtask check-ui                                   # dashboard bundle fresh + token-only CSS/HTML
//! ```
//! The default CI runs the core adapter suites and Lean proofs. Use `--all-adapters` for
//! experimental adapter suites and `--quint` for the full model suite. With `cargo-nextest` on
//! `PATH` the workspace tests run as `cargo nextest run --profile ci` (every test, benchmarks
//! included) plus `cargo test --doc`; without it, as `cargo test`.
//!
//! `cargo xtask test` is the local loop: `--fast` (default) the pure-core nextest profile,
//! `--impacted` only what SACE's symbol graph says the branch's changes reach
//! (`sace impacted-tests --run`), `--bench` only the multi-minute benchmarks, `--full` everything.
//!

use std::env;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

/// Lean tokens that weaken a proof: `sorry`/`admit` leave goals open; a user `axiom` adds an
/// unproven assumption (the proofs may rely only on Lean core's `propext`/`Quot.sound`/...).
const FORBIDDEN_LEAN_TOKENS: [&str; 3] = ["sorry", "admit", "axiom"];

/// Dashboard assets under `crates/sace-server/ui/` that must use Apollo `var(--sace-...)` tokens:
/// no raw `#` (hex colors, fragment hacks) may appear in them.
const UI_TOKEN_ONLY_FILES: [&str; 5] = [
    "base.css",
    "graph.css",
    "pages.css",
    "overlays.css",
    "shell.html",
];

type Result<T = ()> = std::result::Result<T, String>;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let outcome = match args.first().map(String::as_str) {
        Some("ci") => ci(&args[1..]),
        Some("test") => test(&args[1..]),
        Some("check-sorry") => check_sorry(&repo_root().join("proofs")).map(|n| {
            println!("check-sorry: OK ({n} .lean files, zero sorry/admit/axiom)");
        }),
        Some("check-harness") => check_harness(&repo_root()).map(|n| {
            println!("check-harness: OK ({n} `test = false` crates have no #[cfg(test)] code)");
        }),
        Some("check-clippy-config") => check_clippy_config(&repo_root()).map(|n| {
            println!(
                "check-clippy-config: OK ({n} per-crate clippy.toml files include every root rule)"
            );
        }),
        Some("check-ui") => check_ui(&repo_root()).map(|n| {
            println!("check-ui: OK ({n} token-only UI assets, dist/app.js matches src/*.ts)");
        }),
        Some("-h" | "--help") | None => {
            print_help();
            Ok(())
        }
        Some(other) => Err(format!(
            "unknown xtask `{other}` (try `cargo xtask --help`)"
        )),
    };
    match outcome {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("xtask: error: {e}");
            ExitCode::FAILURE
        }
    }
}

fn print_help() {
    println!(
        "cargo xtask <task>\n\n\
         Tasks:\n  \
         ci [--all-adapters] [--quint] [--skip-lean] [--skip-ts]\n    \
           Run workspace checks, core adapter suites, and Lean proofs.\n    \
           --all-adapters adds Go, PHP, Swift, SFC, HCL and SQL suites.\n  \
         test [--fast | --impacted [--base <ref>] [--suite <name>] | --bench | --full]\n    \
           Local test loop over cargo-nextest: --fast (default) pure-core profile,\n    \
           --impacted only SACE-symbol-impacted suites and tests (sace impacted-tests --run),\n    \
           --bench only the benchmarks, --full every test (the CI profile).\n  \
         check-sorry           fail if proofs/**/*.lean contains sorry/admit/axiom\n  \
         check-harness         fail if a `test = false` crate grows #[cfg(test)] code\n  \
         check-clippy-config   fail if a per-crate clippy.toml drops a root rule\n  \
         check-ui              fail if ui/dist/app.js is stale or ui CSS/HTML has a raw `#`"
    );
}

/// Repository root (the parent of this crate's manifest directory).
fn repo_root() -> PathBuf {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    manifest.parent().unwrap_or(manifest).to_path_buf()
}

/// Wall-clock timer for step durations (reported to humans only).
fn timer() -> Instant {
    #[expect(
        clippy::disallowed_methods,
        reason = "xtask reports step timings to humans; it is not engine code and never replays"
    )]
    Instant::now()
}

struct Ci {
    root: PathBuf,
    timings: Vec<(String, Duration)>,
}

impl Ci {
    /// Run `program args` in `dir` (relative to the repo root), streaming its output.
    fn run(&mut self, label: &str, dir: &str, program: &str, args: &[&str]) -> Result {
        println!("\n==> [{label}] {program} {}", args.join(" "));
        let started = timer();
        let status = sace_host::program_command(program, None)
            .args(args)
            .current_dir(sace_host::plain_path(&self.root.join(dir)))
            .status()
            .map_err(|e| format!("[{label}] failed to start `{program}`: {e}"))?;
        self.timings.push((label.to_string(), started.elapsed()));
        if status.success() {
            Ok(())
        } else {
            Err(format!(
                "[{label}] `{program} {}` failed ({status})",
                args.join(" ")
            ))
        }
    }

    fn record(&mut self, label: &str, started: Instant) {
        self.timings.push((label.to_string(), started.elapsed()));
    }

    fn summary(&self) -> String {
        let mut out = String::from("\nxtask ci timings:\n");
        let mut total = Duration::ZERO;
        for (label, d) in &self.timings {
            total += *d;
            let _ = writeln!(out, "  {label:<14} {:>8.2}s", d.as_secs_f64());
        }
        let _ = write!(out, "  {:<14} {:>8.2}s", "total", total.as_secs_f64());
        out
    }
}

fn ci(flags: &[String]) -> Result {
    if let Some(bad) = flags
        .iter()
        .find(|a| !["--quint", "--skip-lean", "--skip-ts", "--all-adapters"].contains(&a.as_str()))
    {
        return Err(format!("unknown `ci` flag `{bad}`"));
    }
    let mut ci = Ci {
        root: repo_root(),
        timings: Vec::new(),
    };
    let result = ci_steps(&mut ci, flags);
    println!("{}", ci.summary());
    if result.is_ok() {
        println!("xtask ci: OK");
    }
    result
}

fn test_node_adapter(ci: &mut Ci, label: &str, dir: &str) -> Result {
    if needs_npm_ci(&ci.root.join(dir)) {
        ci.run(label, dir, "npm", &["ci", "--no-audit", "--no-fund"])?;
    }
    ci.run(label, dir, "npm", &["test"])
}

fn ci_steps(ci: &mut Ci, flags: &[String]) -> Result {
    let has = |flag: &str| flags.iter().any(|arg| arg == flag);
    let all_adapters = has("--all-adapters");
    ci.run("fmt", ".", "cargo", &["fmt", "--all", "--", "--check"])?;
    let started = timer();
    let crates = check_harness(&ci.root)?;
    ci.record("check-harness", started);
    println!("check-harness: OK ({crates} `test = false` crates have no #[cfg(test)] code)");
    let started = timer();
    let configs = check_clippy_config(&ci.root)?;
    ci.record("clippy-config", started);
    println!(
        "check-clippy-config: OK ({configs} per-crate clippy.toml files include every root rule)"
    );
    let mut scope = vec!["--workspace"];
    if !all_adapters {
        scope.extend([
            "--exclude",
            "sace-adapter-hcl",
            "--exclude",
            "sace-adapter-sql",
        ]);
    }
    let mut clippy = vec!["clippy"];
    clippy.extend(&scope);
    clippy.extend(["--all-targets", "--", "-D", "warnings"]);
    ci.run("clippy", ".", "cargo", &clippy)?;

    if has("--skip-ts") {
        println!("\n==> [ts-adapter] skipped (--skip-ts); E2E suites need adapters/ts/dist");
    } else {
        test_node_adapter(ci, "ts-adapter", "adapters/ts")?;
        // The dashboard build reuses the TypeScript compiler that `npm ci` just installed.
        let started = timer();
        let assets = check_ui(&ci.root)?;
        ci.record("check-ui", started);
        println!("check-ui: OK ({assets} token-only UI assets, dist/app.js matches src/*.ts)");
    }
    test_node_adapter(ci, "quint-adapter", "adapters/quint")?;
    ci.run("rs-adapter", "adapters/rs", "cargo", &["test", "--locked"])?;
    let python = if cfg!(windows) { "python" } else { "python3" };
    ci.run(
        "py-adapter",
        ".",
        python,
        &[
            "-B",
            "-m",
            "unittest",
            "adapters/py/test_sace_adapter_py.py",
        ],
    )?;

    if all_adapters {
        test_experimental_adapters(ci)?;
    }
    let nextest = has_nextest();
    // `cargo nextest run --profile ci` runs every test (benchmarks included) but no doctests.
    let mut test = if nextest {
        vec!["nextest", "run", "--profile", "ci"]
    } else {
        vec!["test"]
    };
    test.extend(&scope);
    if !all_adapters {
        // These suites live in shared test binaries. Keep general bridge and router coverage.
        // nextest emulates libtest's `-- --skip <substring>` exactly.
        test.extend([
            "--",
            "--skip",
            "go_adapter_e2e::",
            "--skip",
            "sfc_adapter_e2e::",
            "--skip",
            "swift_adapter_e2e::",
            "--skip",
            "hcl_builtin_imports_projects_and_renames_via_sace_mcp",
        ]);
    }
    ci.run("test", ".", "cargo", &test)?;
    if nextest {
        let mut doc = vec!["test", "--doc"];
        doc.extend(&scope);
        ci.run("doctest", ".", "cargo", &doc)?;
    }
    if has("--skip-lean") {
        println!("\n==> [lean] skipped (--skip-lean)");
    } else {
        ci.run("lean", "proofs", "lake", &["build"])?;
        let started = timer();
        let files = check_sorry(&ci.root.join("proofs"))?;
        ci.record("check-sorry", started);
        println!("check-sorry: OK ({files} .lean files, zero sorry/admit/axiom)");
    }
    if has("--quint") {
        ci.run("quint", "models", "bash", &["check.sh", "all"])?;
    }
    Ok(())
}

/// Whether `cargo-nextest` is installed (on `PATH`).
fn has_nextest() -> bool {
    sace_host::resolve_program("cargo-nextest", None).is_some()
}

/// `cargo xtask test`: the local test loop (see the module docs).
fn test(flags: &[String]) -> Result {
    let mut ci = Ci {
        root: repo_root(),
        timings: Vec::new(),
    };
    let result = test_steps(&mut ci, flags);
    println!("{}", ci.summary());
    result
}

fn test_steps(ci: &mut Ci, flags: &[String]) -> Result {
    let mode = test_mode(flags)?;
    if !has_nextest() {
        return Err(
            "`cargo xtask test` runs cargo-nextest: install it with `cargo install cargo-nextest \
             --locked` (or run `cargo test --workspace`)"
                .into(),
        );
    }
    match mode {
        TestMode::Profile(profile) => ci.run(
            profile,
            ".",
            "cargo",
            &["nextest", "run", "--workspace", "--profile", profile],
        ),
        TestMode::Impacted(extra) => {
            let mut args = vec![
                "run",
                "--quiet",
                "--package",
                "sace-server",
                "--bin",
                "sace",
                "--",
                "impacted-tests",
                "--run",
            ];
            args.extend(extra.iter().map(String::as_str));
            ci.run("impacted", ".", "cargo", &args)
        }
    }
}

/// What `cargo xtask test` runs.
#[derive(Debug, PartialEq, Eq)]
enum TestMode {
    /// `cargo nextest run --workspace --profile <profile>`.
    Profile(&'static str),
    /// `sace impacted-tests --run` with these extra arguments (`--base <ref>`, `--suite <name>`).
    Impacted(Vec<String>),
}

fn test_mode(flags: &[String]) -> Result<TestMode> {
    let mut mode: Option<TestMode> = None;
    let mut extra = Vec::new();
    let mut impacted = false;
    let mut args = flags.iter();
    while let Some(flag) = args.next() {
        let profile = match flag.as_str() {
            "--fast" => Some("fast"),
            "--bench" => Some("bench"),
            "--full" => Some("ci"),
            "--impacted" => {
                impacted = true;
                None
            }
            "--base" | "--suite" => {
                let value = args
                    .next()
                    .filter(|v| !v.starts_with('-'))
                    .ok_or_else(|| format!("`{flag}` needs a value"))?;
                extra.extend([flag.clone(), value.clone()]);
                None
            }
            other => return Err(format!("unknown `test` flag `{other}`")),
        };
        if let Some(profile) = profile {
            if mode.is_some() || impacted {
                return Err("choose one of --fast, --impacted, --bench or --full".into());
            }
            mode = Some(TestMode::Profile(profile));
        }
    }
    if impacted {
        if mode.is_some() {
            return Err("choose one of --fast, --impacted, --bench or --full".into());
        }
        return Ok(TestMode::Impacted(extra));
    }
    if !extra.is_empty() {
        return Err("--base and --suite need --impacted".into());
    }
    Ok(mode.unwrap_or(TestMode::Profile("fast")))
}

fn test_experimental_adapters(ci: &mut Ci) -> Result {
    ci.run("go-vet", "adapters/go", "go", &["vet", "./..."])?;
    ci.run(
        "go-adapter",
        "adapters/go",
        "go",
        &["test", "-race", "./..."],
    )?;
    ci.run(
        "php-deps",
        "adapters/php",
        "composer",
        &["install", "--no-interaction", "--no-progress"],
    )?;
    ci.run("php-adapter", "adapters/php", "php", &["tests/run.php"])?;
    ci.run(
        "swift-adapter",
        "adapters/swift",
        "swift",
        &["build", "-c", "release"],
    )?;
    test_node_adapter(ci, "sfc-adapter", "adapters/sfc")
}

/// `npm ci` is needed when `node_modules` is missing or older than `package-lock.json`.
fn needs_npm_ci(pkg_dir: &Path) -> bool {
    let mtime = |p: &Path| fs::metadata(p).and_then(|m| m.modified()).ok();
    match (
        mtime(&pkg_dir.join("node_modules/.package-lock.json")),
        mtime(&pkg_dir.join("package-lock.json")),
    ) {
        (Some(installed), Some(lock)) => installed < lock,
        _ => true,
    }
}

/// Clippy uses the `clippy.toml` nearest to each crate and never merges files, so a per-crate
/// override (used to add stricter bans to the pure crates) silently DROPS every root rule it
/// does not repeat. Require every rule line of the root file to appear verbatim in each one.
fn check_clippy_config(root: &Path) -> Result<usize> {
    let root_cfg = fs::read_to_string(root.join("clippy.toml"))
        .map_err(|e| format!("cannot read root clippy.toml: {e}"))?;
    let rules: Vec<&str> = root_cfg
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();
    let crates_dir = root.join("crates");
    let entries = fs::read_dir(&crates_dir)
        .map_err(|e| format!("cannot read {}: {e}", crates_dir.display()))?;
    let mut configs: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|e| e.path().join("clippy.toml")))
        .filter(|p| p.is_file())
        .collect();
    configs.sort();
    let mut missing = Vec::new();
    for cfg in &configs {
        let text =
            fs::read_to_string(cfg).map_err(|e| format!("cannot read {}: {e}", cfg.display()))?;
        let have: Vec<&str> = text.lines().map(str::trim).collect();
        for rule in &rules {
            if !have.contains(rule) {
                let shown = cfg.strip_prefix(root).unwrap_or(cfg);
                missing.push(format!("{}: missing `{rule}`", shown.display()));
            }
        }
    }
    if missing.is_empty() {
        Ok(configs.len())
    } else {
        Err(format!(
            "per-crate clippy.toml must repeat every root rule (files are not merged):\n  {}",
            missing.join("\n  ")
        ))
    }
}

/// Crates that set `test = false` (to skip linking an empty unit-test harness) must not contain
/// `#[cfg(test)]` code, which `cargo test` would otherwise silently never build or run.
/// Verifies the embedded dashboard: token-only CSS / shell HTML, then `build.mjs --check`
/// (strict `tsc` type-check plus a byte-for-byte freshness check of the checked-in bundle).
fn check_ui(root: &Path) -> Result<usize> {
    let ui = root.join("crates").join("sace-server").join("ui");
    let mut findings = Vec::new();
    for name in UI_TOKEN_ONLY_FILES {
        let path = ui.join(name);
        let source = fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        findings.extend(
            hash_lines(&source)
                .into_iter()
                .map(|line| format!("crates/sace-server/ui/{name}:{line}")),
        );
    }
    if !findings.is_empty() {
        return Err(format!(
            "raw `#` in token-only UI assets (use var(--sace-...) tokens): {}",
            findings.join(", ")
        ));
    }
    let status = sace_host::command("node")
        .arg(ui.join("build.mjs"))
        .arg("--check")
        .current_dir(root)
        .status()
        .map_err(|e| format!("failed to start `node` (Node.js is required for check-ui): {e}"))?;
    if status.success() {
        Ok(UI_TOKEN_ONLY_FILES.len())
    } else {
        Err(format!(
            "`node crates/sace-server/ui/build.mjs --check` failed ({status}); \
             run `node crates/sace-server/ui/build.mjs` and commit dist/app.js"
        ))
    }
}

/// 1-based numbers of the lines that contain a `#`.
fn hash_lines(source: &str) -> Vec<usize> {
    source
        .lines()
        .enumerate()
        .filter(|(_, line)| line.contains('#'))
        .map(|(index, _)| index + 1)
        .collect()
}

fn check_harness(root: &Path) -> Result<usize> {
    let crates_dir = root.join("crates");
    let entries = fs::read_dir(&crates_dir)
        .map_err(|e| format!("cannot read {}: {e}", crates_dir.display()))?;
    let mut crate_dirs: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    crate_dirs.sort();
    let mut checked = 0;
    let mut offenders = Vec::new();
    for dir in crate_dirs {
        let Ok(manifest) = fs::read_to_string(dir.join("Cargo.toml")) else {
            continue;
        };
        if !manifest.lines().any(|l| l.trim() == "test = false") {
            continue;
        }
        checked += 1;
        let mut sources = Vec::new();
        collect_files(&dir.join("src"), "rs", &mut sources)?;
        for src in sources {
            let text = fs::read_to_string(&src)
                .map_err(|e| format!("cannot read {}: {e}", src.display()))?;
            if text
                .lines()
                .any(|l| l.trim_start().starts_with("#[cfg(test)]"))
            {
                let shown = src.strip_prefix(root).unwrap_or(&src);
                offenders.push(shown.display().to_string());
            }
        }
    }
    if offenders.is_empty() {
        Ok(checked)
    } else {
        Err(format!(
            "#[cfg(test)] code in a `test = false` crate would never run; set `test = true` in its \
             Cargo.toml:\n  {}",
            offenders.join("\n  ")
        ))
    }
}

/// Scan every `.lean` file under `proofs_dir` (skipping `.lake/` build output) and fail if a
/// forbidden token appears in CODE. Comments (`--`, nested `/- -/`) and string literals are
/// stripped first, so prose like "zero `sorry`" in docs does not trip the check.
fn check_sorry(proofs_dir: &Path) -> Result<usize> {
    let mut files = Vec::new();
    collect_files(proofs_dir, "lean", &mut files)?;
    if files.is_empty() {
        return Err(format!(
            "no .lean files found under {}",
            proofs_dir.display()
        ));
    }
    let mut hits = Vec::new();
    for file in &files {
        let text =
            fs::read_to_string(file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        for (line_no, token) in forbidden_tokens(&strip_lean_comments_and_strings(&text)) {
            let shown = file.strip_prefix(proofs_dir).unwrap_or(file);
            hits.push(format!("proofs/{}:{line_no}: `{token}`", shown.display()));
        }
    }
    if hits.is_empty() {
        Ok(files.len())
    } else {
        Err(format!(
            "proofs must not contain sorry/admit/axiom:\n  {}",
            hits.join("\n  ")
        ))
    }
}

/// Recursively collect `*.{ext}` files under `dir` in sorted order, skipping Lean's `.lake/`.
fn collect_files(dir: &Path, ext: &str, out: &mut Vec<PathBuf>) -> Result {
    let entries =
        fs::read_dir(dir).map_err(|e| format!("cannot read dir {}: {e}", dir.display()))?;
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            if path.file_name() != Some(OsStr::new(".lake")) {
                collect_files(&path, ext, out)?;
            }
        } else if path.extension() == Some(OsStr::new(ext)) {
            out.push(path);
        }
    }
    Ok(())
}

/// Replace Lean comments and string-literal contents with spaces, preserving newlines so line
/// numbers stay exact. Block comments nest (`/- /- -/ -/`), as in Lean.
fn strip_lean_comments_and_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let blank = |c: char| if c == '\n' { '\n' } else { ' ' };
    let mut i = 0;
    let mut depth = 0usize;
    let mut in_string = false;
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if depth > 0 {
            if c == '/' && next == Some('-') {
                depth += 1;
                out.push_str("  ");
                i += 2;
            } else if c == '-' && next == Some('/') {
                depth -= 1;
                out.push_str("  ");
                i += 2;
            } else {
                out.push(blank(c));
                i += 1;
            }
        } else if in_string {
            if c == '\\' {
                out.push(' ');
                if let Some(n) = next {
                    out.push(blank(n));
                }
                i += 2;
            } else {
                in_string = c != '"';
                out.push(blank(c));
                i += 1;
            }
        } else if c == '/' && next == Some('-') {
            depth = 1;
            out.push_str("  ");
            i += 2;
        } else if c == '-' && next == Some('-') {
            while i < chars.len() && chars[i] != '\n' {
                out.push(' ');
                i += 1;
            }
        } else if c == '"' {
            in_string = true;
            out.push(' ');
            i += 1;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

/// `(1-based line, token)` for every whole-word forbidden token in comment-free Lean code.
fn forbidden_tokens(code: &str) -> Vec<(usize, &'static str)> {
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let mut hits = Vec::new();
    for (idx, line) in code.lines().enumerate() {
        for word in line.split(|c: char| !is_ident(c)) {
            if let Some(tok) = FORBIDDEN_LEAN_TOKENS.iter().find(|t| **t == word) {
                hits.push((idx + 1, *tok));
            }
        }
    }
    hits
}

#[cfg(test)]
mod tests {
    use super::{
        TestMode, forbidden_tokens, hash_lines, strip_lean_comments_and_strings, test_mode,
    };

    fn mode(flags: &[&str]) -> Result<TestMode, String> {
        test_mode(&flags.iter().map(|f| (*f).to_string()).collect::<Vec<_>>())
    }

    #[test]
    fn test_modes_select_one_nextest_profile_or_the_impacted_run() {
        assert_eq!(mode(&[]), Ok(TestMode::Profile("fast")));
        assert_eq!(mode(&["--fast"]), Ok(TestMode::Profile("fast")));
        assert_eq!(mode(&["--bench"]), Ok(TestMode::Profile("bench")));
        assert_eq!(mode(&["--full"]), Ok(TestMode::Profile("ci")));
        assert_eq!(mode(&["--impacted"]), Ok(TestMode::Impacted(Vec::new())));
        assert_eq!(
            mode(&["--impacted", "--base", "HEAD~1", "--suite", "rust"]),
            Ok(TestMode::Impacted(
                ["--base", "HEAD~1", "--suite", "rust"]
                    .map(String::from)
                    .to_vec()
            ))
        );
        assert!(mode(&["--fast", "--full"]).is_err());
        assert!(mode(&["--impacted", "--bench"]).is_err());
        assert!(mode(&["--base", "HEAD"]).is_err());
        assert!(mode(&["--impacted", "--base"]).is_err());
        assert!(mode(&["--nope"]).is_err());
    }

    fn scan(src: &str) -> Vec<(usize, &'static str)> {
        forbidden_tokens(&strip_lean_comments_and_strings(src))
    }

    #[test]
    fn flags_sorry_admit_and_axiom_in_code() {
        let src =
            "theorem t : True := by\n  sorry\naxiom bad : False\nexample : True := by admit\n";
        assert_eq!(scan(src), vec![(2, "sorry"), (3, "axiom"), (4, "admit")]);
    }

    #[test]
    fn ignores_comments_strings_and_longer_identifiers() {
        let src = "/-! zero `sorry`, standard axioms -/\n-- sorry\n/- nested /- sorry -/ axiom -/\n\
                   def s := \"sorry\"\ntheorem no_sorry_here : True := trivial\ndef axioms := 1\n";
        assert_eq!(scan(src), vec![]);
    }

    #[test]
    fn ui_hash_scan_reports_every_raw_hash_line() {
        let css = ".a {\n  color: var(--sace-fg-primary);\n}\n.b { color: #fff; }\n.c::after { content: \"#\"; }\n";
        assert_eq!(hash_lines(css), vec![4, 5]);
        assert!(hash_lines("<div class=\"x\"></div>\n").is_empty());
    }

    #[test]
    fn keeps_line_numbers_across_block_comments() {
        let src = "/- a\nb\nc -/\nsorry\n";
        assert_eq!(scan(src), vec![(4, "sorry")]);
    }
}
