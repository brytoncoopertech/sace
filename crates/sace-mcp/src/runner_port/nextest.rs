//! cargo-nextest: `cargo nextest run` narrowed to the impacted Rust tests with ONE anchored
//! `-E 'test(/^(.*::)?(a|b)$/)'` filterset, and (with a repo root) `--workspace` replaced by the
//! `-p <pkg>` packages that own them, so Cargo never builds or links untouched workspace crates.
use super::{Narrowed, RunnerBackend, ToolCall, flag_value, names::Cargo, normalized_tool};
use crate::runner_impact::{ImpactTestPlan, ImpactedTest, runner_filter_args};
use crate::test_runner::TestRunSpec;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub(super) struct CargoNextest;

/// The nextest file every profile (and its `default-filter`) is read from.
const NEXTEST_CONFIG: &str = ".config/nextest.toml";

/// `cargo nextest run` / `cargo-nextest` options taking a separate value (`--opt <value>`).
const VALUE_OPTIONS: &[&str] = &[
    "-p",
    "--package",
    "--exclude",
    "--bin",
    "--test",
    "--example",
    "--bench",
    "-F",
    "--features",
    "--target",
    "--target-dir",
    "--manifest-path",
    "-P",
    "--profile",
    "--cargo-profile",
    "-j",
    "--jobs",
    "--build-jobs",
    "--test-threads",
    "--threads",
    "--retries",
    "--partition",
    "--run-ignored",
    "--platform-filter",
    "--color",
    "--config",
    "--config-file",
    "--tool-config-file",
    "--message-format",
    "--message-format-version",
    "--failure-output",
    "--success-output",
    "--status-level",
    "--final-status-level",
    "--show-progress",
    "--max-fail",
    "--archive-file",
    "--archive-format",
    "--extract-to",
    "--workspace-remap",
    "--binaries-metadata",
    "--cargo-metadata",
    "--target-dir-remap",
    "--stress-count",
    "--stress-duration",
    "--no-tests",
    "-Z",
    "-E",
    "--filterset",
    "--filter-expr",
];

/// Options that already select packages or targets: `--workspace` is then not replaced.
const TARGET_SELECTION: &[&str] = &[
    "-p",
    "--package",
    "--exclude",
    "--bin",
    "--bins",
    "--test",
    "--tests",
    "--example",
    "--examples",
    "--bench",
    "--benches",
    "--lib",
    "--all-targets",
    "--manifest-path",
];

impl RunnerBackend for CargoNextest {
    fn name(&self) -> &'static str {
        "nextest"
    }

    fn programs(&self) -> &'static [&'static str] {
        &["cargo", "cargo-nextest"]
    }

    fn action(&self) -> &'static [&'static str] {
        &["run", "r"]
    }

    /// Rust tests are classified for the `cargo` convention; nextest runs the same tests.
    fn owner(&self) -> &'static str {
        "cargo"
    }

    /// `cargo nextest run|r`, `cargo-nextest nextest run|r` or `cargo-nextest run|r`.
    fn recognizes(&self, command: &str, args: &[String]) -> bool {
        action_at(command, args).is_some()
    }

    fn global_input(&self, path: &str, file: &str) -> bool {
        Cargo.global_input(path, file)
            || path == NEXTEST_CONFIG
            || path.ends_with(&format!("/{NEXTEST_CONFIG}"))
    }

    fn selects_by_name(&self) -> bool {
        true
    }

    fn narrow(
        &self,
        spec: &TestRunSpec,
        call: &ToolCall,
        plan: &ImpactTestPlan,
        root: Option<&Path>,
        _matched: bool,
    ) -> Result<Option<Narrowed>, String> {
        filterset_selection(spec, call, &plan.tests, root)
    }
}

/// Index (in the tool's own `args`) of the `run` / `r` action of a nextest invocation.
fn action_at(command: &str, args: &[String]) -> Option<usize> {
    let mut words = args
        .iter()
        .enumerate()
        .filter(|(_, arg)| !arg.starts_with(['-', '+']));
    let (first_at, first) = words.next()?;
    let (at, action) = match (command, first.as_str()) {
        ("cargo" | "cargo-nextest", "nextest") => words.next()?,
        ("cargo-nextest", _) => (first_at, first),
        _ => return None,
    };
    matches!(action.as_str(), "run" | "r").then_some(at)
}

/// Index in `spec.args` of the `run` / `r` action of the nextest invocation `call`.
fn run_action(spec: &TestRunSpec, call: &ToolCall) -> Option<usize> {
    let program = match call.args_at {
        0 => spec.command.as_str(),
        at => spec.args.get(at - 1)?.as_str(),
    };
    action_at(normalized_tool(program), &spec.args[call.args_at..]).map(|i| call.args_at + i)
}

/// `spec` narrowed to the impacted tests with one `-E` filterset and, when every impacted test
/// maps to a Cargo package under `root`, `--workspace` replaced by those packages.
fn filterset_selection(
    spec: &TestRunSpec,
    call: &ToolCall,
    tests: &[ImpactedTest],
    root: Option<&Path>,
) -> Result<Option<Narrowed>, String> {
    let names: BTreeSet<String> = tests
        .iter()
        .flat_map(|t| t.filters.iter().cloned())
        .collect();
    if names.is_empty() {
        return Ok(None);
    }
    if tests.iter().any(|t| t.filters.is_empty()) {
        return Err("cannot derive filters for every impacted test in this suite".into());
    }
    if call.script {
        return Err("cannot forward a nextest filterset safely through the package script".into());
    }
    let start = run_action(spec, call).ok_or("cannot locate the `nextest run` action")? + 1;
    let separator = spec.args[start..]
        .iter()
        .position(|a| a == "--")
        .map(|i| start + i);
    let end = separator.unwrap_or(spec.args.len());
    let run = &spec.args[start..end];
    check_no_selection(run)?;
    if let Some(at) = separator {
        check_harness_args(&spec.args[at + 1..])?;
    }
    let mut args = spec.args.clone();
    let mut filter = runner_filter_args("nextest", &names);
    // The profile's `default-filter` may exclude every impacted test (benchmarks): that is an
    // empty narrowed run, not a failure.
    if !run
        .iter()
        .any(|a| a == "--no-tests" || a.starts_with("--no-tests="))
    {
        filter.insert(0, "--no-tests=warn".into());
    }
    args.splice(end..end, filter);
    let mut how = "test filterset".to_string();
    if let Some(packages) = root.and_then(|root| owning_packages(root, tests))
        && let Some(scoped) = replace_workspace(&args, start, end, &packages)
    {
        how = format!("test filterset in {} package(s)", packages.len());
        args = scoped;
    }
    Ok(Some(Narrowed {
        args,
        names: names.into_iter().collect(),
        how,
    }))
}

/// Refuse a `nextest run` argument list that already selects tests by filterset or name.
fn check_no_selection(run: &[String]) -> Result<(), String> {
    let mut i = 0;
    while let Some(arg) = run.get(i) {
        if arg == "-E"
            || arg.starts_with("-E")
            || arg == "--filterset"
            || arg.starts_with("--filterset=")
            || arg == "--filter-expr"
            || arg.starts_with("--filter-expr=")
        {
            return Err("`cargo nextest run` already selects tests with a filterset".into());
        }
        if !arg.starts_with('-') {
            return Err("`cargo nextest run` already selects tests with a name filter".into());
        }
        i += if VALUE_OPTIONS.contains(&arg.as_str()) {
            2
        } else {
            1
        };
    }
    Ok(())
}

/// Refuse emulated libtest arguments after `--` that select tests by name (`--skip <p>` and
/// plain flags still intersect safely with the filterset).
fn check_harness_args(harness: &[String]) -> Result<(), String> {
    let mut i = 0;
    while let Some(arg) = harness.get(i) {
        if arg == "--skip" {
            i += 2;
            continue;
        }
        if !arg.starts_with('-') || arg == "--exact" {
            return Err("`cargo nextest run` already selects tests after `--`".into());
        }
        i += 1;
    }
    Ok(())
}

/// The Cargo packages (under `root`) owning every one of `tests`, or `None` when one of them
/// maps to none.
fn owning_packages(root: &Path, tests: &[ImpactedTest]) -> Option<BTreeSet<String>> {
    tests
        .iter()
        .map(|t| cargo_package_of(root, &t.path))
        .collect()
}

/// Name of the Cargo package owning repo-relative `path`: the `[package] name` of the nearest
/// `Cargo.toml` from `path`'s directory up to (and including) `root`. `None` for paths leaving
/// the repository, or when the nearest manifest has no `[package]` (a virtual workspace).
pub fn cargo_package_of(root: &Path, path: &str) -> Option<String> {
    let rel = Path::new(path);
    if rel.is_absolute()
        || rel
            .components()
            .any(|c| !matches!(c, std::path::Component::Normal(_)))
    {
        return None;
    }
    rel.ancestors().skip(1).find_map(|dir| {
        let text = fs::read_to_string(root.join(dir).join("Cargo.toml")).ok()?;
        // A nested manifest with its own `[workspace]` is not a member of `root`'s workspace.
        let nested = !dir.as_os_str().is_empty() && text.lines().any(|l| l.trim() == "[workspace]");
        Some((!nested).then(|| package_name(&text)).flatten())
    })?
}

/// `name` of the `[package]` table of Cargo manifest `text`.
fn package_name(text: &str) -> Option<String> {
    let mut in_package = false;
    for line in text.lines().map(str::trim) {
        if line.starts_with('[') {
            in_package = line == "[package]";
            continue;
        }
        if !in_package {
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        if key.trim() != "name" {
            continue;
        }
        let name = value
            .trim()
            .strip_prefix('"')?
            .split('"')
            .next()
            .filter(|n| !n.is_empty())?;
        return name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
            .then(|| name.to_string());
    }
    None
}

/// `args` with the `--workspace` / `--all` of `args[start..end]` replaced by `-p <pkg>` per
/// package; `None` when the run does not select the workspace, or already selects packages or
/// targets itself.
fn replace_workspace(
    args: &[String],
    start: usize,
    end: usize,
    packages: &BTreeSet<String>,
) -> Option<Vec<String>> {
    if packages.is_empty() {
        return None;
    }
    let run = &args[start..end];
    let mut workspace = Vec::new();
    let mut i = 0;
    while let Some(arg) = run.get(i) {
        if TARGET_SELECTION
            .iter()
            .any(|flag| flag_value(run, i, &[flag]).is_some() || arg == flag)
            || (arg.starts_with("-p") && arg.len() > 2)
        {
            return None;
        }
        if arg == "--workspace" || arg == "--all" {
            workspace.push(start + i);
        }
        i += if VALUE_OPTIONS.contains(&arg.as_str()) {
            2
        } else {
            1
        };
    }
    let first = *workspace.first()?;
    let mut out = Vec::with_capacity(args.len() + packages.len() * 2);
    for (i, arg) in args.iter().enumerate() {
        if i == first {
            for package in packages {
                out.push("-p".to_string());
                out.push(package.clone());
            }
        }
        if !workspace.contains(&i) {
            out.push(arg.clone());
        }
    }
    Some(out)
}

/// `spec` (a `cargo nextest run --workspace` or `cargo test --workspace` command without its own
/// package or target selection) restricted to `packages`; `None` when it cannot be.
pub fn scope_to_packages(spec: &TestRunSpec, packages: &BTreeSet<String>) -> Option<TestRunSpec> {
    let call = super::tool_call(spec, None).ok().flatten()?;
    let start = match call.runner.name() {
        "nextest" => run_action(spec, &call)?,
        "cargo" => {
            call.args_at
                + spec.args[call.args_at..]
                    .iter()
                    .position(|a| a == "test" || a == "t")?
        }
        _ => return None,
    } + 1;
    let end = spec.args[start..]
        .iter()
        .position(|a| a == "--")
        .map_or(spec.args.len(), |i| start + i);
    let args = replace_workspace(&spec.args, start, end, packages)?;
    Some(TestRunSpec {
        args,
        ..spec.clone()
    })
}

#[cfg(test)]
mod tests {
    use super::{cargo_package_of, package_name, scope_to_packages};
    use crate::runner_impact::{
        ImpactTestPlan, ImpactedTest, is_fallback_path, runner_filter_args,
    };
    use crate::runner_port::{apply_impact_plan, apply_impact_plan_in, test_runner_kind};
    use crate::test_runner::{ScratchDir, TestRunSpec};
    use std::collections::BTreeSet;
    use std::fs;

    fn spec(command: &str, args: &[&str]) -> TestRunSpec {
        TestRunSpec::new(
            command,
            args.iter().map(|arg| (*arg).into()).collect(),
            None,
            None,
        )
    }

    fn test(path: &str, name: &str) -> ImpactedTest {
        ImpactedTest {
            path: path.into(),
            runner: "cargo".into(),
            name: name.into(),
            filters: vec![name.into()],
            symbol_id: name.into(),
            container_id: path.into(),
            kind: "function".into(),
            language: "rust".into(),
            depth: 1,
        }
    }

    fn plan(tests: Vec<ImpactedTest>) -> ImpactTestPlan {
        ImpactTestPlan {
            tests,
            ..ImpactTestPlan::default()
        }
    }

    /// A two-crate workspace: `crates/a` (package `alpha`) and `crates/b` (package `beta`).
    fn workspace() -> ScratchDir {
        let dir = ScratchDir::create().unwrap();
        let root = dir.path();
        fs::write(
            root.join("Cargo.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        )
        .unwrap();
        for (dir, name) in [("crates/a", "alpha"), ("crates/b", "beta")] {
            fs::create_dir_all(root.join(dir).join("src")).unwrap();
            fs::create_dir_all(root.join(dir).join("tests")).unwrap();
            fs::write(
                root.join(dir).join("Cargo.toml"),
                format!(
                    "[package]\nname = \"{name}\" # the crate\nversion.workspace = true\n\n\
                     [dependencies]\nname = {{ path = \"x\" }}\n"
                ),
            )
            .unwrap();
        }
        dir
    }

    #[test]
    fn recognizes_cargo_nextest_run_and_its_aliases() {
        for (program, args) in [
            ("cargo", &["nextest", "run"][..]),
            ("cargo", &["nextest", "r", "--workspace"][..]),
            ("cargo", &["+nightly", "--locked", "nextest", "run"][..]),
            ("cargo-nextest", &["nextest", "run"][..]),
            ("cargo-nextest", &["run"][..]),
            ("cargo-nextest.exe", &["r"][..]),
        ] {
            assert_eq!(
                test_runner_kind(&spec(program, args)),
                Some("nextest"),
                "{program} {args:?}"
            );
        }
        assert_eq!(test_runner_kind(&spec("cargo", &["test"])), Some("cargo"));
        assert_eq!(
            test_runner_kind(&spec("cargo", &["nextest", "list"])),
            None,
            "`nextest list` runs no tests"
        );
        assert_eq!(test_runner_kind(&spec("cargo", &["build"])), None);
    }

    #[test]
    fn filterset_matches_whole_names_at_any_module_depth() {
        let names: BTreeSet<String> = ["merges_clean", "a.b"].map(String::from).into();
        assert_eq!(
            runner_filter_args("nextest", &names),
            ["-E", r"test(/^(.*::)?(a\.b|merges_clean)$/)"]
        );
    }

    #[test]
    fn narrows_with_one_anchored_filterset_and_keeps_harness_flags() {
        let plan = plan(vec![
            test("crates/a/src/lib.rs", "parses"),
            test("crates/a/tests/it.rs", "round_trips"),
        ]);
        let (narrowed, impact) = apply_impact_plan(
            spec(
                "cargo",
                &["nextest", "run", "--profile", "fast", "--", "--nocapture"],
            ),
            &plan,
        );
        assert_eq!(
            narrowed.args,
            [
                "nextest",
                "run",
                "--profile",
                "fast",
                "--no-tests=warn",
                "-E",
                r"test(/^(.*::)?(parses|round_trips)$/)",
                "--",
                "--nocapture"
            ],
            "{impact:?}"
        );
        assert_eq!(
            impact.tests,
            Some(vec!["parses".to_string(), "round_trips".to_string()])
        );
        assert!(impact.note.unwrap().contains("impacted `nextest`"));
    }

    #[test]
    fn workspace_runs_are_replaced_by_the_owning_packages() {
        let dir = workspace();
        let plan = plan(vec![
            test("crates/b/tests/it.rs", "beta_works"),
            test("crates/a/src/deep/mod.rs", "alpha_works"),
            test("crates/b/src/lib.rs", "beta_unit"),
        ]);
        let (narrowed, impact) = apply_impact_plan_in(
            spec("cargo", &["nextest", "run", "--workspace", "--locked"]),
            &plan,
            Some(dir.path()),
        );
        assert_eq!(
            narrowed.args,
            [
                "nextest",
                "run",
                "-p",
                "alpha",
                "-p",
                "beta",
                "--locked",
                "--no-tests=warn",
                "-E",
                r"test(/^(.*::)?(alpha_works|beta_unit|beta_works)$/)"
            ],
            "{impact:?}"
        );
        assert!(impact.note.unwrap().contains("in 2 package(s)"));
        let (all, _) = apply_impact_plan_in(
            spec("cargo", &["nextest", "r", "--all"]),
            &plan,
            Some(dir.path()),
        );
        assert_eq!(&all.args[2..6], ["-p", "alpha", "-p", "beta"]);
    }

    #[test]
    fn unmapped_tests_or_explicit_selection_keep_the_workspace() {
        let dir = workspace();
        // `tests/top.rs` sits under the virtual workspace manifest: no package owns it.
        let unmapped = plan(vec![
            test("crates/a/src/lib.rs", "alpha_works"),
            test("tests/top.rs", "top_level"),
        ]);
        let (narrowed, _) = apply_impact_plan_in(
            spec("cargo", &["nextest", "run", "--workspace"]),
            &unmapped,
            Some(dir.path()),
        );
        assert_eq!(&narrowed.args[..3], ["nextest", "run", "--workspace"]);
        assert_eq!(narrowed.args[4], "-E");
        let mapped = plan(vec![test("crates/a/src/lib.rs", "alpha_works")]);
        for selection in [
            &["--workspace", "--exclude", "beta"][..],
            &["--workspace", "--lib"][..],
            &["--workspace", "--package=alpha"][..],
        ] {
            let mut args = vec!["nextest", "run"];
            args.extend(selection);
            let (narrowed, _) =
                apply_impact_plan_in(spec("cargo", &args), &mapped, Some(dir.path()));
            assert!(
                narrowed.args.iter().any(|a| a == "--workspace"),
                "{selection:?}: {:?}",
                narrowed.args
            );
            assert!(narrowed.args.iter().any(|a| a == "-E"));
        }
        // Without a root, nothing is resolved: only the filterset is added.
        let (rootless, _) =
            apply_impact_plan(spec("cargo", &["nextest", "run", "--workspace"]), &mapped);
        assert_eq!(&rootless.args[..3], ["nextest", "run", "--workspace"]);
    }

    #[test]
    fn existing_filters_and_underivable_names_fall_back_to_the_full_command() {
        let plan_ok = plan(vec![test("crates/a/src/lib.rs", "works")]);
        for args in [
            &["nextest", "run", "-E", "test(=x)"][..],
            &["nextest", "run", "-Etest(=x)"][..],
            &["nextest", "run", "--filterset=test(=x)"][..],
            &["nextest", "run", "some_name"][..],
            &["nextest", "run", "--", "some_name"][..],
            &["nextest", "run", "--", "--exact", "x"][..],
        ] {
            let original = spec("cargo", args);
            let (narrowed, impact) = apply_impact_plan(original.clone(), &plan_ok);
            assert_eq!(narrowed.args, original.args, "{args:?}");
            assert!(impact.tests.is_none(), "{args:?}");
            assert!(impact.note.unwrap().contains("FULL command"));
        }
        // Option values and `--skip <pattern>` are not name filters.
        let (narrowed, impact) = apply_impact_plan(
            spec(
                "cargo",
                &["nextest", "run", "-p", "alpha", "--", "--skip", "slow"],
            ),
            &plan_ok,
        );
        assert!(impact.tests.is_some(), "{impact:?}");
        assert_eq!(narrowed.args[4..6], ["--no-tests=warn", "-E"]);
        let (narrowed, _) = apply_impact_plan(
            spec("cargo", &["nextest", "run", "--no-tests", "fail"]),
            &plan_ok,
        );
        assert_eq!(
            narrowed.args[..5],
            ["nextest", "run", "--no-tests", "fail", "-E"]
        );
        let mut nameless = test("crates/a/src/lib.rs", "macro_tests");
        nameless.filters.clear();
        let (narrowed, impact) = apply_impact_plan(
            spec("cargo", &["nextest", "run"]),
            &plan(vec![plan_ok.tests[0].clone(), nameless]),
        );
        assert_eq!(narrowed.args, ["nextest", "run"]);
        assert!(impact.note.unwrap().contains("cannot derive filters"));
    }

    #[test]
    fn empty_impact_and_fallback_plans_run_the_full_command() {
        let (narrowed, impact) =
            apply_impact_plan(spec("cargo", &["nextest", "run"]), &plan(Vec::new()));
        assert_eq!(narrowed.args, ["nextest", "run"]);
        assert!(impact.note.unwrap().contains("no impacted `nextest` tests"));
        let fallback = ImpactTestPlan {
            fallback_to_full: true,
            fallback_reason: Some("`Cargo.toml` changed".into()),
            ..plan(vec![test("crates/a/src/lib.rs", "works")])
        };
        let (narrowed, impact) = apply_impact_plan(spec("cargo", &["nextest", "run"]), &fallback);
        assert_eq!(narrowed.args, ["nextest", "run"]);
        assert!(impact.note.unwrap().contains("`Cargo.toml` changed"));
    }

    #[test]
    fn nextest_config_is_a_global_input() {
        assert!(is_fallback_path(".config/nextest.toml"));
        assert!(is_fallback_path("sub/.config/nextest.toml"));
        assert!(is_fallback_path("crates/a/Cargo.toml"));
        assert!(is_fallback_path("rust-toolchain.toml"));
        assert!(!is_fallback_path(".config/other.toml"));
        assert!(!is_fallback_path("crates/a/src/lib.rs"));
    }

    #[test]
    fn package_names_come_from_the_nearest_manifest() {
        let dir = workspace();
        let root = dir.path();
        assert_eq!(
            cargo_package_of(root, "crates/a/src/x/y.rs").as_deref(),
            Some("alpha")
        );
        assert_eq!(
            cargo_package_of(root, "crates/b/tests/it.rs").as_deref(),
            Some("beta")
        );
        assert_eq!(cargo_package_of(root, "tests/top.rs"), None);
        // A nested, separate workspace (its own `[workspace]`) is not a member.
        fs::create_dir_all(root.join("tools/own/src")).unwrap();
        fs::write(
            root.join("tools/own/Cargo.toml"),
            "[package]\nname = \"own\"\n\n[workspace]\n",
        )
        .unwrap();
        assert_eq!(cargo_package_of(root, "tools/own/src/lib.rs"), None);
        assert_eq!(cargo_package_of(root, "../crates/a/src/lib.rs"), None);
        assert_eq!(cargo_package_of(root, "/crates/a/src/lib.rs"), None);
        assert_eq!(
            package_name("[package]\nname = 'single'\n"),
            None,
            "only basic strings are read"
        );
        assert_eq!(
            package_name("[lib]\nname = \"lib\"\n[package]\nname=\"p-1_x\"\n").as_deref(),
            Some("p-1_x")
        );
    }

    #[test]
    fn scope_to_packages_replaces_only_unscoped_workspace_runs() {
        let packages: BTreeSet<String> = ["beta", "alpha"].map(String::from).into();
        let scoped = scope_to_packages(
            &spec(
                "cargo",
                &["nextest", "run", "--workspace", "--", "--nocapture"],
            ),
            &packages,
        )
        .unwrap();
        assert_eq!(
            scoped.args,
            [
                "nextest",
                "run",
                "-p",
                "alpha",
                "-p",
                "beta",
                "--",
                "--nocapture"
            ]
        );
        let cargo = scope_to_packages(&spec("cargo", &["test", "--all"]), &packages).unwrap();
        assert_eq!(cargo.args, ["test", "-p", "alpha", "-p", "beta"]);
        assert!(scope_to_packages(&spec("cargo", &["nextest", "run"]), &packages).is_none());
        assert!(
            scope_to_packages(
                &spec("cargo", &["nextest", "run", "--workspace", "-p", "x"]),
                &packages
            )
            .is_none()
        );
        assert!(scope_to_packages(&spec("npm", &["test"]), &packages).is_none());
        assert!(
            scope_to_packages(
                &spec("cargo", &["nextest", "run", "--workspace"]),
                &BTreeSet::new()
            )
            .is_none()
        );
    }
}
