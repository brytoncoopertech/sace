//! The test-runner port: one shared launcher parser, suite scoping and fallback policy over a
//! registry of [`RunnerBackend`]s ([`RUNNERS`] / [`runner_for_name`]). Each runner family's
//! recognition, configuration inputs and narrowing strategy live in its own submodule.
use crate::repo_config::{NarrowTemplate, ResolvedSuite};
use crate::runner_impact::{ImpactTestPlan, ImpactedTest, SuiteScope, regex_escape};
use crate::test_runner::{ImpactRun, TestRunSpec, child_path_var, program_resolves};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

mod files;
mod gradle;
mod names;
mod nextest;
mod nx;
mod quint;
mod vitest;
mod xcode;

/// One registered test runner: how its invocations are recognized, which files steer it, which
/// impacted tests it owns, and how it narrows a command to them. Every runner-specific decision
/// lives in an implementation; the shared launcher parser, suite scoping and fallback policy
/// dispatch through [`runner_for_name`] / [`RUNNERS`] only.
trait RunnerBackend: Sync {
    /// Registry name (`[tests.x] runner = "<name>"`, [`test_runner_kind`]).
    fn name(&self) -> &'static str;

    /// Normalized program names launching the runner (no `.exe` / version suffix).
    fn programs(&self) -> &'static [&'static str];

    /// Subcommands selecting the test action (`cargo test`); empty: the program alone.
    fn action(&self) -> &'static [&'static str] {
        &[]
    }

    /// Runner convention owning its impacted tests (`ImpactedTest::runner`; `""`: every test).
    fn owner(&self) -> &'static str;

    /// Whether `command` with its own `args` invokes this runner's test action.
    fn recognizes(&self, command: &str, args: &[String]) -> bool {
        self.programs().contains(&command)
            && (self.action().is_empty() || leading_action(args, self.action()))
    }

    /// Whether repo file `path` (named `file`) configures this runner for every test.
    fn global_input(&self, _path: &str, _file: &str) -> bool {
        false
    }

    /// Whether directory entry `entry` (at `path`) can redefine this runner's test discovery.
    fn changes_discovery(&self, _entry: &str, _path: &Path) -> bool {
        false
    }

    /// Whether `test` belongs to this runner even outside a suite's file scope.
    fn owns(&self, test: &ImpactedTest) -> bool {
        let owner = self.owner();
        owner.is_empty() || owner == test.runner || self.name() == test.runner
    }

    /// Whether the runner selects tests by name, so convention-owned impacted tests outside
    /// the suite's scope are kept (file runners only see files under their cwd).
    fn selects_by_name(&self) -> bool {
        false
    }

    /// Whether a narrowed command may still be forwarded through a `package.json` script.
    fn forwards_through_scripts(&self) -> bool {
        true
    }

    /// Extension of the single input module a `test` action takes (Quint's `.qnt`).
    fn local_module_ext(&self) -> Option<&'static str> {
        None
    }

    /// `spec` narrowed to the impacted tests of `plan` (`Ok(None)`: none of them is ours).
    fn narrow(
        &self,
        spec: &TestRunSpec,
        call: &ToolCall,
        plan: &ImpactTestPlan,
        root: Option<&Path>,
        matched: bool,
    ) -> Result<Option<Narrowed>, String>;
}

impl std::fmt::Debug for dyn RunnerBackend {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.name())
    }
}

/// Every registered runner, in launcher-parser match order.
static RUNNERS: &[&dyn RunnerBackend] = &[
    // Before `Cargo`: `cargo nextest run` is nextest's own action, never `cargo test`.
    &nextest::CargoNextest,
    &names::Cargo,
    &names::Pytest,
    &names::Node,
    &names::Phpunit,
    &names::Go,
    &names::Swift,
    &quint::Quint,
    &vitest::Vitest,
    &nx::Nx,
    &xcode::Xcode,
    &gradle::Gradle,
    &files::Bun,
    &files::Jest,
    &files::Deno,
    &files::Playwright,
];

/// The registered runner called `name` (or else launched by program `name`): a registry name
/// wins, so `cargo` stays `cargo test` although `cargo nextest` shares its program.
fn runner_for_name(name: &str) -> Option<&'static dyn RunnerBackend> {
    let runners = || RUNNERS.iter().copied();
    runners()
        .find(|runner| runner.name() == name)
        .or_else(|| runners().find(|runner| runner.programs().contains(&name)))
}

/// Whether the first non-option argument is one of `action`.
fn leading_action(args: &[String], action: &[&str]) -> bool {
    args.iter()
        .find(|arg| !arg.starts_with(['-', '+']))
        .is_some_and(|arg| action.contains(&arg.as_str()))
}

/// Shared inputs plus every runner's global inputs. A dependency setup file can affect other
/// runners in the same tree, so these guards are applied before scoping tests to a suite.
pub(super) fn is_global_input(path: &str) -> bool {
    let file = path.rsplit('/').next().unwrap_or(path);
    matches!(
        file,
        "sace.toml"
            | "package.json"
            | "package-lock.json"
            | "npm-shrinkwrap.json"
            | "pnpm-lock.yaml"
            | "pnpm-workspace.yaml"
            | "bun.lockb"
            | "turbo.json"
            | "tsconfig.json"
    ) || has_ext(file, &["lock"])
        || file.starts_with(".env")
        || file.starts_with(".babelrc")
        || file.starts_with("babel.config.")
        || (file.starts_with("tsconfig.") && has_ext(file, &["json"]))
        || RUNNERS.iter().any(|runner| runner.global_input(path, file))
}

/// Legacy owner for repositories without an explicit suite.
pub(super) fn default_owner(path: &str, language: &str) -> &'static str {
    let candidates = [
        ("cargo", &["rs"][..], "rust"),
        ("pytest", &["py"], "python"),
        ("phpunit", &["php"], "php"),
        ("go", &["go"], "go"),
        ("quint", &["qnt"], "quint"),
        ("swift", &["swift"], "swift"),
        ("gradle", &["java", "kt", "groovy", "scala"], ""),
        ("xcode", &["m", "mm"], ""),
    ];
    candidates
        .iter()
        .find(|(_, exts, lang)| (!lang.is_empty() && *lang == language) || has_ext(path, exts))
        .map_or("node", |(name, _, _)| *name)
}

pub(super) fn known_runner(name: &str) -> bool {
    runner_for_name(name).is_some()
}

fn suite_runner(suite: &ResolvedSuite, root: Option<&Path>) -> Option<&'static dyn RunnerBackend> {
    if let Some(name) = &suite.runner {
        return runner_for_name(name);
    }
    let (program, args) = suite.command.split_first()?;
    parse(
        program,
        args,
        suite.cwd.clone().unwrap_or_default(),
        root,
        true,
    )
    .ok()
    .flatten()
    .map(|call| call.runner)
}

pub(super) fn suite_scope(suite: &ResolvedSuite, root: Option<&Path>) -> SuiteScope {
    SuiteScope {
        allow_opaque: suite.narrow.is_some() || suite_runner(suite, root).is_some(),
        cwd: suite.cwd.clone().unwrap_or_default(),
        matches: suite.matches.clone(),
    }
}

pub(super) fn suite_runner_owns(
    suite: &ResolvedSuite,
    test: &ImpactedTest,
    root: Option<&Path>,
) -> bool {
    suite_runner(suite, root).is_some_and(|runner| runner.owns(test))
}

/// Identify the registered runner reached by a command.
pub fn test_runner_kind(spec: &TestRunSpec) -> Option<&'static str> {
    tool_call(spec, None)
        .ok()
        .flatten()
        .map(|call| call.runner.name())
}

fn tool_call(spec: &TestRunSpec, root: Option<&Path>) -> Result<Option<ToolCall>, String> {
    let cwd = spec.cwd.clone().filter(|p| p != ".").unwrap_or_default();
    parse(&spec.command, &spec.args, cwd, root, true)
}

fn normalized_tool(command: &str) -> &str {
    let command = command.strip_prefix("@informalsystems/").unwrap_or(command);
    if command.starts_with('@') {
        return command;
    }
    let command = exe_name(command);
    command.split_once('@').map_or(command, |(tool, _)| tool)
}

/// Unwrap launchers while tracking where the tool's arguments begin in the original argv.
fn parse<'a>(
    mut command: &'a str,
    args: &'a [String],
    mut cwd: String,
    root: Option<&Path>,
    scripts: bool,
) -> Result<Option<ToolCall>, String> {
    let mut at = 0;
    while let Some(next) = launcher_target(command, args, at, &mut cwd)? {
        command = next.0;
        at = next.1;
    }
    let tool = normalized_tool(command);
    let own = &args[at..];
    if let Some(runner) = RUNNERS.iter().copied().find(|r| r.recognizes(tool, own)) {
        return Ok(Some(ToolCall {
            runner,
            args_at: at,
            cwd,
            npm_script: false,
            script: false,
            script_args: Vec::new(),
        }));
    }
    let Some((name, offset)) = script_name(tool, own, root, &cwd) else {
        if matches!(tool, "pnpm" | "yarn") {
            let sub = manager_action(own);
            if let Some(i) = sub
                && let Some(mut call) = parse(&own[i], &own[i + 1..], cwd, root, false)?
            {
                call.args_at += at + i + 1;
                return Ok(Some(call));
            }
        }
        return Ok(None);
    };
    if !scripts {
        return Ok(None);
    }
    let Some(body) = package_script(root, &cwd, name) else {
        return Ok(None);
    };
    // Compound scripts may execute another copy of the suite before or after this command.
    // Only the final command receives the caller's extra argv.
    if body.split(['&', '|', ';', '\n']).any(|part| {
        part.split_whitespace()
            .next()
            .is_some_and(|head| matches!(head, "cd" | "pushd" | "popd"))
    }) {
        return Ok(None);
    }
    let body = body
        .rsplit(['&', '|', ';', '\n'])
        .next()
        .unwrap_or(&body)
        .trim();
    if body.contains(['$', '`', '(', '<', '>', '\'', '"']) {
        return Ok(None);
    }
    let words: Vec<String> = body.split_whitespace().map(str::to_owned).collect();
    let mut words = words.as_slice();
    while words
        .first()
        .is_some_and(|word| env_assignment(word) || word == "cross-env")
    {
        words = &words[1..];
    }
    let Some((program, script_args)) = words.split_first() else {
        return Ok(None);
    };
    let Some(mut call) = parse(program, script_args, cwd, root, false)? else {
        return Ok(None);
    };
    call.script_args = script_args[call.args_at..].to_vec();
    call.args_at = at + offset;
    call.npm_script = tool == "npm";
    call.script = true;
    Ok(Some(call))
}

fn env_assignment(word: &str) -> bool {
    word.split_once('=').is_some_and(|(name, _)| {
        !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    })
}

fn launcher_target<'a>(
    program: &str,
    args: &'a [String],
    at: usize,
    cwd: &mut String,
) -> Result<Option<(&'a str, usize)>, String> {
    let tool = exe_name(program);
    let mut i = at;
    let sub = args.get(i).map(String::as_str);
    let target = match tool {
        "env" | "cross-env" => {
            while args
                .get(i)
                .is_some_and(|a| env_assignment(a) || a == "-i" || a == "--ignore-environment")
            {
                i += 1;
            }
            i + usize::from(args.get(i).is_some_and(|a| a == "--"))
        }
        "uv" | "poetry" | "hatch" if sub == Some("run") => {
            i + 1 + usize::from(args.get(i + 1).is_some_and(|a| a == "--"))
        }
        "php" if sub.is_some_and(|s| exe_name(s) == "phpunit") => i,
        "py" | "python" | "python2" | "python3" if sub == Some("-m") => i + 1,
        "npx" | "bunx" | "pnpx" | "npm" | "pnpm" | "yarn" | "bun" => {
            while let Some(arg) = args.get(i).filter(|a| a.starts_with('-') && *a != "--") {
                if let Some((dir, used)) =
                    flag_value(args, i, &["-C", "--dir", "--prefix", "--cwd"])
                {
                    *cwd = join_rel(cwd, dir)?;
                    i += used;
                } else if matches!(
                    arg.as_str(),
                    "-y" | "--yes" | "-q" | "--quiet" | "-s" | "--silent" | "--no" | "--no-install"
                ) {
                    i += 1;
                } else {
                    return Err(format!(
                        "`{tool}` option `{arg}` (workspace filters need a package scan; pass `-C <dir>` instead)"
                    ));
                }
            }
            let sub = args.get(i).map_or("", String::as_str);
            match (tool, sub) {
                ("npx" | "bunx" | "pnpx", _) => i + usize::from(sub == "--"),
                ("npm", "exec" | "x")
                | ("pnpm", "exec" | "dlx")
                | ("yarn", "exec")
                | ("bun", "x") => i + 1 + usize::from(args.get(i + 1).is_some_and(|a| a == "--")),
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    Ok(args.get(target).map(|arg| (arg.as_str(), target + 1)))
}

fn manager_action(args: &[String]) -> Option<usize> {
    let mut at = 0;
    while let Some(a) = args.get(at) {
        if a == "--" {
            return None;
        }
        if !a.starts_with('-') {
            return Some(at);
        }
        at +=
            flag_value(args, at, &["-C", "--dir", "--prefix", "--cwd"]).map_or(1, |(_, used)| used);
    }
    None
}

fn script_name<'a>(
    manager: &str,
    args: &'a [String],
    root: Option<&Path>,
    cwd: &str,
) -> Option<(&'a str, usize)> {
    let at = manager_action(args)?;
    let sub = args[at].as_str();
    match (manager, sub) {
        ("npm", "test" | "t" | "tst") | ("pnpm" | "yarn", "test" | "t") => Some(("test", at + 1)),
        ("npm" | "pnpm" | "yarn" | "bun", "run" | "run-script") => {
            Some((args.get(at + 1)?.as_str(), at + 2))
        }
        ("pnpm" | "yarn", name) if package_script(root, cwd, name).is_some() => {
            Some((name, at + 1))
        }
        _ => None,
    }
}

fn relative_to<'a>(cwd: &str, path: &'a str) -> Option<&'a str> {
    if cwd.is_empty() {
        Some(path)
    } else {
        path.strip_prefix(cwd)?.strip_prefix('/')
    }
}

pub use nextest::{cargo_package_of, scope_to_packages};

pub fn apply_impact_plan(spec: TestRunSpec, plan: &ImpactTestPlan) -> (TestRunSpec, ImpactRun) {
    apply_impact_plan_in(spec, plan, None)
}

pub fn apply_impact_plan_in(
    spec: TestRunSpec,
    plan: &ImpactTestPlan,
    root: Option<&Path>,
) -> (TestRunSpec, ImpactRun) {
    apply_in_suite(spec, plan, root, None)
}

/// [`apply_impact_plan_in`] for a `sace.toml` suite: its declared runner, narrowing template and
/// `match` scope steer the narrowing (`run_tests(suite:, impacted_only: true)`).
pub fn apply_in_suite(
    spec: TestRunSpec,
    plan: &ImpactTestPlan,
    root: Option<&Path>,
    suite: Option<&ResolvedSuite>,
) -> (TestRunSpec, ImpactRun) {
    if plan.fallback_to_full {
        let reason = plan
            .fallback_reason
            .as_deref()
            .unwrap_or("fallback_to_full");
        return (
            spec,
            full_run(&format!("impact selection fell back ({reason})")),
        );
    }
    let result = narrow(&spec, plan, root, suite);
    match result {
        Ok((key, Narrowed { args, names, how })) => {
            let note = format!(
                "impacted_only: running {} impacted `{key}` {how} ({} symbols visited)",
                names.len(),
                plan.visited_symbols
            );
            (
                TestRunSpec { args, ..spec },
                ImpactRun {
                    tests: Some(names),
                    note: Some(note),
                },
            )
        }
        Err(why) => (spec, full_run(&why)),
    }
}

fn narrow(
    spec: &TestRunSpec,
    plan: &ImpactTestPlan,
    root: Option<&Path>,
    suite: Option<&ResolvedSuite>,
) -> Result<(String, Narrowed), String> {
    let declared = suite.and_then(|s| s.runner.as_deref());
    let template = suite.and_then(|s| s.narrow.as_ref());
    let parsed = match tool_call(spec, root) {
        Ok(parsed) => parsed,
        Err(_) if template.is_some() && declared.is_some() => None,
        Err(reason) => return Err(reason),
    };
    let runner = match declared {
        Some(name) => runner_for_name(name),
        None => parsed.as_ref().map(|c| c.runner),
    };
    if let (Some(declared), Some(call)) = (declared, &parsed)
        && runner.is_some_and(|runner| runner.name() != call.runner.name())
    {
        return Err(format!(
            "declared runner `{declared}` does not match parsed runner `{}`",
            call.runner.name()
        ));
    }
    let cwd = parsed
        .as_ref()
        .map(|c| c.cwd.clone())
        .or_else(|| spec.cwd.clone())
        .filter(|p| p != ".")
        .unwrap_or_default();
    let scope = SuiteScope {
        allow_opaque: false,
        cwd,
        matches: suite.map_or_else(Vec::new, |s| s.matches.clone()),
    };
    if runner.is_none() && template.is_none() {
        return Err(format!(
            "`{}` is not a recognized test runner",
            declared.unwrap_or(&spec.command)
        ));
    }
    if scope.matches.is_empty()
        && let (Some(root), Some(runner)) = (root, runner)
        && custom_discovery(root, &scope.cwd, runner)
    {
        return Err(
            "runner configuration can change test discovery; declare complete suite match globs"
                .into(),
        );
    }
    let key = runner.map_or_else(|| declared.unwrap_or("configured"), |r| r.name());
    let selected = ImpactTestPlan {
        tests: plan
            .tests
            .iter()
            .filter(|t| {
                let owned = runner.is_some_and(|r| r.owns(t));
                (scope.contains(&t.path)
                    && (!scope.matches.is_empty() || owned || runner.is_none()))
                    || (template.is_none()
                        && owned
                        && runner.is_some_and(RunnerBackend::selects_by_name))
            })
            .cloned()
            .collect(),
        visited_symbols: plan.visited_symbols,
        ..ImpactTestPlan::default()
    };
    let call = parsed.filter(|call| runner.is_some_and(|r| call.runner.name() == r.name()));
    if let Some(template) = template {
        return template_selection(spec, &scope, &selected.tests, template, call.as_ref())
            .map(|n| (key.to_string(), n));
    }
    let runner = runner.ok_or("missing runner")?;
    let call = call.unwrap_or_else(|| ToolCall {
        runner,
        args_at: 0,
        cwd: scope.cwd,
        npm_script: false,
        script: false,
        script_args: Vec::new(),
    });
    if call.script && !runner.forwards_through_scripts() {
        return Err("this package script cannot forward a narrowed command safely".into());
    }
    let narrowed = runner.narrow(spec, &call, &selected, root, !scope.matches.is_empty())?;
    narrowed.map(|n| (key.to_string(), n)).ok_or_else(|| {
        format!(
            "no impacted `{key}` tests ({} impacted test(s) in total, {} symbols visited)",
            plan.tests.len(),
            plan.visited_symbols
        )
    })
}

fn test_files(cwd: &str, tests: &[ImpactedTest]) -> Result<Vec<String>, String> {
    tests
        .iter()
        .filter_map(|t| relative_to(cwd, &t.path))
        .map(|path| {
            if safe_arg(path) {
                Ok(format!("./{path}"))
            } else {
                Err(format!("unsafe characters in test path `{path}`"))
            }
        })
        .collect::<Result<BTreeSet<_>, _>>()
        .map(|files| files.into_iter().collect())
}

/// Configuration can redefine test discovery. Without explicit match globs, an opaque
/// project config is a reason to keep the original command.
fn custom_discovery(root: &Path, cwd: &str, runner: &dyn RunnerBackend) -> bool {
    Path::new(cwd).ancestors().any(|dir| {
        fs::read_dir(root.join(dir))
            .into_iter()
            .flatten()
            .filter_map(Result::ok)
            .any(|entry| {
                runner.changes_discovery(&entry.file_name().to_string_lossy(), &entry.path())
            })
    })
}

fn file_changes_discovery(path: &Path, keys: &[&str]) -> bool {
    fs::read_to_string(path).map_or(true, |text| {
        text.split(|ch: char| !ch.is_alphanumeric() && ch != '_')
            .any(|word| keys.contains(&word))
    })
}

fn template_selection(
    spec: &TestRunSpec,
    scope: &SuiteScope,
    tests: &[ImpactedTest],
    template: &NarrowTemplate,
    call: Option<&ToolCall>,
) -> Result<Narrowed, String> {
    if scope.matches.is_empty() {
        return Err("a configured narrowing template requires suite match globs".into());
    }
    let files = test_files(&scope.cwd, tests)?;
    if files.is_empty() {
        return Err("no impacted tests in the configured suite".into());
    }
    if call.is_some_and(|c| c.script) {
        return Err(
            "configured templates require an argv-forwarding wrapper or direct command".into(),
        );
    }
    let mut args = spec.args.clone();
    if template
        .names
        .iter()
        .filter(|a| a.starts_with('-'))
        .any(|flag| {
            args.iter().any(|arg| {
                arg == flag || arg.strip_prefix(flag).is_some_and(|s| s.starts_with('='))
            })
        })
    {
        return Err("the configured name filter is already present".into());
    }
    args.extend(files.iter().cloned());
    if tests.iter().all(|t| !t.filters.is_empty()) {
        let names: BTreeSet<_> = tests
            .iter()
            .flat_map(|t| t.filters.iter())
            .map(|n| regex_escape(n))
            .collect();
        let pattern = names.into_iter().collect::<Vec<_>>().join("|");
        args.extend(template.names.iter().map(|arg| {
            if arg == "{names_regex}" {
                pattern.clone()
            } else {
                arg.clone()
            }
        }));
    }
    Ok(Narrowed {
        args,
        names: files,
        how: "test file(s)".into(),
    })
}

#[cfg(test)]
pub(super) fn quint_test_call(spec: &TestRunSpec) -> Option<ModuleCall> {
    let call = tool_call(spec, None).ok().flatten()?;
    module_call(spec, &call)
}

fn module_call(spec: &TestRunSpec, call: &ToolCall) -> Option<ModuleCall> {
    let ext = call.runner.local_module_ext()?;
    if call.script {
        return None;
    }
    let test_at = call.args_at + spec.args[call.args_at..].iter().position(|a| a == "test")?;
    let file = spec.args[test_at + 1..]
        .iter()
        .find(|arg| !arg.starts_with('-') && has_ext(arg, &[ext]))
        .cloned();
    Some(ModuleCall { test_at, file })
}

/// The FULL-command outcome of an `impacted_only` run that could not be narrowed.
pub(super) fn full_run(why: &str) -> ImpactRun {
    ImpactRun {
        tests: None,
        note: Some(format!("impacted_only: ran the FULL command: {why}")),
    }
}

/// A runner invocation that accepts one test module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ModuleCall {
    /// Index in `spec.args` of the `test` subcommand (`0` when `quint` is the program itself).
    pub(super) test_at: usize,
    /// The input module: the first `*.qnt` argument after `test` (as written, e.g. `./m.qnt`).
    pub(super) file: Option<String>,
}

/// `<dir>/node_modules/.bin/quint` (relative to `root`) of the nearest ancestor `dir` of
/// `module` holding an installed Quint CLI under `root` (`models/commit.qnt` ->
/// `models/node_modules/.bin/quint`, then `node_modules/.bin/quint`). `None` for absolute or
/// `..` module paths.
fn local_runner_bin(root: &Path, module: &str, tool: &str) -> Option<String> {
    let module = module.trim_start_matches("./");
    if module.starts_with('/') || module.split('/').any(|s| s == "..") {
        return None;
    }
    Path::new(module).ancestors().skip(1).find_map(|dir| {
        let bin = dir.join("node_modules").join(".bin").join(tool);
        let candidates = if cfg!(windows) {
            vec![bin.with_extension("cmd"), bin.with_extension("exe")]
        } else {
            vec![bin]
        };
        candidates
            .into_iter()
            .find(|candidate| root.join(candidate).is_file())
            .and_then(|candidate| candidate.to_str().map(str::to_owned))
    })
}

/// `run_tests` of a `quint test <module>.qnt` command whose program is a bare `quint` missing
/// from `PATH`, or an `npx` / `bunx` / `pnpx` launch of it: Quint is normally a `devDependency`
/// of the models package (`models/node_modules/.bin/quint`), and `npx quint` at the sandbox root
/// resolves no local install (it would fetch an unrelated registry package). Such a command runs
/// the module's nearest installed `<dir>/node_modules/.bin/quint` ([`local_runner_bin`]) instead,
/// with the launcher arguments dropped. The sparse overlay mirrors that `node_modules` as ONE
/// symlink into `repo_root` (nothing copied, never written), so the relative program resolves
/// inside the sandbox. Every other command (and any run without `repo_root`) is unchanged.
pub(super) fn with_local_runner(mut spec: TestRunSpec, repo_root: Option<&Path>) -> TestRunSpec {
    let (Some(root), Some(invocation)) = (repo_root, tool_call(&spec, repo_root).ok().flatten())
    else {
        return spec;
    };
    let Some(call) = module_call(&spec, &invocation) else {
        return spec;
    };
    let tool = invocation.runner.name();
    let launched = matches!(
        exe_name(&spec.command),
        "npx" | "bunx" | "pnpx" | "npm" | "pnpm" | "yarn" | "bun"
    ) && call.test_at > 0;
    let missing =
        spec.command == tool && !program_resolves(tool, root, child_path_var(&spec).as_deref());
    if !launched && !missing {
        return spec;
    }
    let Some(bin) = call
        .file
        .as_deref()
        .and_then(|f| join_rel(&invocation.cwd, f).ok())
        .and_then(|f| local_runner_bin(root, &f, tool))
    else {
        return spec;
    };
    let cwd = &invocation.cwd;
    let Ok(relative) = Path::new(&bin).strip_prefix(cwd) else {
        return spec;
    };
    spec.cwd = (!cwd.is_empty()).then(|| cwd.clone());
    spec.command = relative.to_string_lossy().into_owned();
    spec.args = spec.args.split_off(call.test_at);
    spec
}

/// A narrowed `impacted_only` command: its new `args`, the selected test names (files, projects
/// or classes) and how to describe them in the note.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Narrowed {
    args: Vec<String>,
    names: Vec<String>,
    how: String,
}

/// Whether `path` has one of `exts` (ASCII case-insensitive, without the dot).
pub(super) fn is_js_source(path: &str) -> bool {
    has_ext(
        path,
        &["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"],
    )
}

pub(super) fn has_ext(path: &str, exts: &[&str]) -> bool {
    Path::new(path)
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| exts.iter().any(|x| e.eq_ignore_ascii_case(x)))
}

/// A recognized test tool inside a (possibly package-manager-wrapped) command.
#[derive(Debug, Clone)]
struct ToolCall {
    runner: &'static dyn RunnerBackend,
    /// Index in `spec.args` of the first argument the tool itself receives.
    args_at: usize,
    /// Directory the tool runs in, relative to `repo_root` (`""`: the root).
    cwd: String,
    /// `npm run <script>`: appended arguments need a `--` separator to reach the script.
    npm_script: bool,
    script: bool,
    /// Arguments a `package.json` script body itself passes the tool (empty when invoked
    /// directly): checked like the caller's own arguments before narrowing.
    script_args: Vec<String>,
}

/// File name of executable `path` without `.exe` / `.cmd` / `.bat`.
pub(super) fn exe_name(path: &str) -> &str {
    let file = path.rsplit(['/', '\\']).next().unwrap_or(path);
    file.rsplit_once('.')
        .filter(|(_, ext)| {
            ["exe", "cmd", "bat"]
                .iter()
                .any(|known| ext.eq_ignore_ascii_case(known))
        })
        .map_or(file, |(base, _)| base)
}

/// `(value, tokens consumed)` when `args[i]` is one of `names` (`--flag v`, `--flag=v`, `-f v`).
pub(super) fn flag_value<'a>(
    args: &'a [String],
    i: usize,
    names: &[&str],
) -> Option<(&'a str, usize)> {
    let arg = args.get(i)?.as_str();
    for name in names {
        if arg == *name {
            return args.get(i + 1).map(|v| (v.as_str(), 2));
        }
        if let Some(v) = arg.strip_prefix(name).and_then(|r| r.strip_prefix('=')) {
            return Some((v, 1));
        }
    }
    None
}

/// `dir` joined to the package-relative `sub` (`""` = the repo root); refuses absolute paths and
/// `..`.
fn join_rel(dir: &str, sub: &str) -> Result<String, String> {
    let sub = sub.trim_start_matches("./").trim_end_matches('/');
    if sub.starts_with('/') || sub.contains(['\\', ':']) || sub.split('/').any(|s| s == "..") {
        return Err(format!("directory `{sub}` leaves the repository"));
    }
    Ok(match (dir.is_empty(), sub.is_empty() || sub == ".") {
        (_, true) => dir.to_string(),
        (true, false) => sub.to_string(),
        (false, false) => format!("{dir}/{sub}"),
    })
}

/// `package.json` `scripts[name]` of `cwd` (relative to `repo_root`).
fn package_script(repo_root: Option<&Path>, cwd: &str, name: &str) -> Option<String> {
    let text = fs::read_to_string(repo_root?.join(cwd).join("package.json")).ok()?;
    let json: Value = serde_json::from_str(&text).ok()?;
    json.get("scripts")?
        .get(name)?
        .as_str()
        .map(ToString::to_string)
}

/// Whether `value` may be appended as ONE argument: package-manager scripts and Nx
/// `run-commands` targets pass appended arguments through a shell, so only a conservative
/// character set is allowed, and never a leading `-` (it would be read as an option).
fn safe_arg(value: &str) -> bool {
    !value.is_empty()
        && !value.starts_with('-')
        && value
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '/' | '@' | '+' | '-'))
}

/// Whether `s` is a Swift / Java / Kotlin identifier (ASCII).
fn is_ident(s: &str) -> bool {
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// `(class, method)` of an impacted test symbol: a class / struct is `(name, None)`; a method
/// is `(Class, Some(method))` only when its name is qualified (`Class.method` / `Class::method`
/// / `Class/method`). An unqualified method's class is NOT guessed from its file name.
fn test_class_of(t: &ImpactedTest) -> Option<(String, Option<String>)> {
    let name = t.name.as_str();
    if matches!(t.kind.as_str(), "class" | "struct" | "object") {
        return is_ident(name).then(|| (name.to_string(), None));
    }
    let (class, method) = name
        .rsplit_once("::")
        .or_else(|| name.rsplit_once('.'))
        .or_else(|| name.rsplit_once('/'))?;
    let class = class.rsplit(['.', ':', '/']).next().unwrap_or(class);
    (is_ident(class) && is_ident(method)).then(|| (class.to_string(), Some(method.to_string())))
}

#[cfg(test)]
mod tests {
    use super::{apply_impact_plan, apply_in_suite, test_runner_kind};
    use crate::repo_config::{LocalConfig, RepoConfig};
    use crate::runner_impact::{ImpactTestPlan, ImpactedTest};
    use crate::test_runner::{ScratchDir, TestRunSpec};
    use std::fs;

    fn spec(command: &str, args: &[&str]) -> TestRunSpec {
        TestRunSpec::new(
            command,
            args.iter().map(|arg| (*arg).into()).collect(),
            None,
            None,
        )
    }

    fn test(path: &str, runner: &str, name: &str) -> ImpactedTest {
        ImpactedTest {
            path: path.into(),
            runner: runner.into(),
            name: name.into(),
            filters: vec![name.into()],
            symbol_id: name.into(),
            container_id: path.into(),
            kind: "test".into(),
            language: String::new(),
            depth: 1,
        }
    }

    #[test]
    fn launcher_parser_locates_the_runner_under_nested_wrappers() {
        for (program, args, expected) in [
            (
                "env.exe",
                &["CI=1", "uv", "run", "py.exe", "-m", "pytest"][..],
                "pytest",
            ),
            ("poetry", &["run", "pytest"][..], "pytest"),
            ("hatch", &["run", "pytest"][..], "pytest"),
            (
                "npx.cmd",
                &["--yes", "playwright", "test"][..],
                "playwright",
            ),
            ("pnpm.cmd", &["exec", "jest"][..], "jest"),
            ("bun.exe", &["x", "vitest", "run"][..], "vitest"),
            ("cargo.exe", &["+stable", "--locked", "t"][..], "cargo"),
            ("vendor\\bin\\phpunit.bat", &[][..], "phpunit"),
        ] {
            assert_eq!(test_runner_kind(&spec(program, args)), Some(expected));
        }
    }

    #[test]
    fn pytest_intersects_the_callers_keyword_expression_with_impact() {
        let plan = ImpactTestPlan {
            tests: vec![test("backend/tests.py", "pytest", "test_happy")],
            ..ImpactTestPlan::default()
        };
        let (narrowed, impact) =
            apply_impact_plan(spec("uv", &["run", "pytest", "-k", "not slow"]), &plan);
        assert_eq!(
            narrowed.args,
            ["run", "pytest", "-k", "(not slow) and (test_happy)"]
        );
        assert!(impact.tests.is_some());
    }

    #[test]
    fn suite_resolves_the_package_script_in_its_cwd_and_scopes_test_files() {
        let root = ScratchDir::create().unwrap();
        let root = root.path();
        fs::create_dir(root.join("frontend")).unwrap();
        fs::write(
            root.join("package.json"),
            r#"{"scripts":{"test":"eslint"}}"#,
        )
        .unwrap();
        fs::write(
            root.join("frontend/package.json"),
            r#"{"scripts":{"test":"vitest run"}}"#,
        )
        .unwrap();
        let config = RepoConfig::parse(
            r#"
            [tests.web]
            command = ["npm", "test"]
            cwd = "frontend"
            match = ["frontend/unit/**/*.ts"]
        "#,
        )
        .unwrap();
        let suite = config.resolve_suite("web", None).unwrap();
        let mut command = spec("npm", &["test"]);
        command.cwd.clone_from(&suite.cwd);
        let plan = ImpactTestPlan {
            tests: vec![
                test("frontend/unit/custom.ts", "node", "kept"),
                test("frontend/e2e/browser.spec.ts", "node", "excluded"),
                test("other/unit/custom.ts", "node", "elsewhere"),
            ],
            ..ImpactTestPlan::default()
        };
        let (narrowed, impact) = apply_in_suite(command, &plan, Some(root), Some(&suite));
        assert_eq!(
            narrowed.args,
            ["test", "--", "unit/custom.ts"],
            "{impact:?}"
        );
    }

    #[test]
    fn local_config_can_replace_the_suite_runner_and_argument_template() {
        let config = RepoConfig::parse(
            r#"
            [tests.unit]
            command = ["wrapper"]
            match = ["test/**/*.ts"]
            runner = "vitest"
            narrow = { files = "{files}", names = ["-t", "{names_regex}"] }
        "#,
        )
        .unwrap();
        let local = LocalConfig::parse(
            r#"
            [tests.unit]
            runner = "bun"
            narrow = { files = "{files}", names = ["--name", "{names_regex}"] }
        "#,
        )
        .unwrap();
        let suite = config.resolve_suite("unit", Some(&local)).unwrap();
        assert_eq!(suite.runner.as_deref(), Some("bun"));
        let plan = ImpactTestPlan {
            tests: vec![test("test/math.ts", "node", "add (fast)")],
            ..ImpactTestPlan::default()
        };
        let (narrowed, impact) = apply_in_suite(spec("wrapper", &[]), &plan, None, Some(&suite));
        assert_eq!(narrowed.args, ["./test/math.ts", "--name", r"add \(fast\)"]);
        assert!(impact.tests.is_some());
    }

    #[test]
    fn bun_keeps_an_existing_name_filter_while_narrowing_files() {
        let plan = ImpactTestPlan {
            tests: vec![test("src/math.test.ts", "node", "2+2")],
            ..ImpactTestPlan::default()
        };
        let (narrowed, impact) = apply_impact_plan(spec("bun", &["test", "-t", "fast"]), &plan);
        assert_eq!(narrowed.args, ["test", "-t", "fast", "./src/math.test.ts"]);
        assert!(impact.tests.is_some());
    }

    #[test]
    fn phpunit_intersection_matches_a_namespaced_test_after_the_prefix() {
        let plan = ImpactTestPlan {
            tests: vec![test(
                "tests/Unit/FooTest.php",
                "phpunit",
                r"Tests\Unit\FooTest::testBar",
            )],
            ..ImpactTestPlan::default()
        };
        let (narrowed, _) = apply_impact_plan(spec("phpunit", &["--filter", "Unit"]), &plan);
        assert_eq!(
            narrowed.args,
            [
                "--filter",
                r"/^(?=.*Unit).*(?:Tests\\Unit\\FooTest::testBar)/i"
            ]
        );
    }

    #[test]
    fn name_filters_keep_impacted_tests_outside_suite_cwd_and_match() {
        let config = RepoConfig::parse(
            r#"
            [tests.workspace]
            command = ["cargo", "test", "--workspace", "--", "--test-threads", "1"]
            cwd = "crates/x"
            match = ["crates/x/**/*.rs"]
        "#,
        )
        .unwrap();
        let suite = config.resolve_suite("workspace", None).unwrap();
        let mut command = spec(
            "cargo",
            &["test", "--workspace", "--", "--test-threads", "1"],
        );
        command.cwd.clone_from(&suite.cwd);
        let plan = ImpactTestPlan {
            tests: vec![
                test("crates/x/src/lib.rs", "cargo", "test_x"),
                test("crates/y/src/lib.rs", "cargo", "test_y"),
            ],
            ..ImpactTestPlan::default()
        };
        let (result, impact) = apply_in_suite(command, &plan, None, Some(&suite));
        assert_eq!(
            result.args,
            [
                "test",
                "--workspace",
                "--",
                "--test-threads",
                "1",
                "test_x",
                "test_y"
            ],
            "{impact:?}"
        );

        let mut pytest = spec("pytest", &["../shared/tests"]);
        pytest.cwd = Some("app".into());
        let plan = ImpactTestPlan {
            tests: vec![test("shared/tests/test_common.py", "pytest", "test_common")],
            ..ImpactTestPlan::default()
        };
        let (result, impact) = apply_impact_plan(pytest, &plan);
        assert_eq!(
            result.args,
            ["../shared/tests", "-k", "test_common"],
            "{impact:?}"
        );
    }

    #[test]
    fn configured_bun_isolate_suite_narrows() {
        let config = RepoConfig::parse(
            r#"
            [tests.frontend]
            command = ["bun", "test", "--isolate"]
        "#,
        )
        .unwrap();
        let suite = config.resolve_suite("frontend", None).unwrap();
        let plan = ImpactTestPlan {
            tests: vec![test("src/math_spec.ts", "node", "adds")],
            ..ImpactTestPlan::default()
        };
        let (narrowed, impact) = apply_in_suite(
            spec("bun", &["test", "--isolate"]),
            &plan,
            None,
            Some(&suite),
        );
        assert_eq!(
            narrowed.args,
            ["test", "--isolate", "./src/math_spec.ts", "-t", "adds"],
            "{impact:?}"
        );
    }

    #[test]
    fn jest_deno_and_playwright_use_their_own_file_arguments() {
        for (runner, file, expected) in [
            (
                "jest",
                "qa/spec.js",
                &["--runTestsByPath", "./qa/spec.js"][..],
            ),
            ("deno", "qa/test.ts", &["test", "./qa/test.ts"]),
            ("playwright", "qa/a.spec.ts", &["test", r"qa\/a\.spec\.ts"]),
        ] {
            let plan = ImpactTestPlan {
                tests: vec![test(file, "node", "works")],
                ..ImpactTestPlan::default()
            };
            let args = if runner == "jest" {
                &[][..]
            } else {
                &["test"][..]
            };
            let (narrowed, impact) = apply_impact_plan(spec(runner, args), &plan);
            assert_eq!(narrowed.args, expected, "{impact:?}");
        }
    }

    #[test]
    fn discovery_overrides_fall_back_and_standard_vitest_config_still_narrows() {
        let fixture = ScratchDir::create().unwrap();
        let root = fixture.path();
        let plan = ImpactTestPlan {
            tests: vec![test("qa/a.test.ts", "node", "works")],
            ..ImpactTestPlan::default()
        };
        let run = |command| apply_in_suite(spec(command, &[]), &plan, Some(root), None).1;
        let config = root.join("vite.config.ts");
        fs::write(&config, "export default { test: { globals: true } }").unwrap();
        assert!(run("vitest").tests.is_some());
        fs::write(
            &config,
            "export default { test: { include: ['qa/**/*.ts'] } }",
        )
        .unwrap();
        assert!(
            run("vitest")
                .note
                .unwrap()
                .contains("change test discovery")
        );
        fs::write(
            root.join("jest.config.js"),
            "module.exports = { testMatch: ['qa/**'] }",
        )
        .unwrap();
        assert!(run("jest").note.unwrap().contains("change test discovery"));
        fs::write(
            root.join("pytest.ini"),
            "[pytest]\npython_files = specs_*.py",
        )
        .unwrap();
        assert!(
            run("pytest")
                .note
                .unwrap()
                .contains("change test discovery")
        );
    }

    #[test]
    fn package_scripts_can_invoke_a_runner_through_pnpm_or_yarn() {
        let fixture = ScratchDir::create().unwrap();
        let root = fixture.path();
        let plan = ImpactTestPlan {
            tests: vec![test("qa/a.test.ts", "node", "works")],
            ..ImpactTestPlan::default()
        };
        for manager in ["pnpm", "yarn"] {
            fs::write(
                root.join("package.json"),
                format!(r#"{{"scripts":{{"test":"{manager} vitest"}}}}"#),
            )
            .unwrap();
            let (result, impact) = apply_in_suite(spec("npm", &["test"]), &plan, Some(root), None);
            assert_eq!(result.args, ["test", "--", "qa/a.test.ts"], "{impact:?}");
        }
    }

    #[test]
    fn unknown_runner_names_are_rejected_in_committed_and_local_config() {
        let config = r#"[tests.unit]
            command = ["wrapper"]
            runner = "typo"
            narrow = { files = "{files}" }
        "#;
        assert!(RepoConfig::parse(config).is_err());
        assert!(LocalConfig::parse(config).is_err());
    }

    #[test]
    fn bun_selects_files_and_escapes_test_names() {
        let plan = ImpactTestPlan {
            tests: vec![test("src/math.test.ts", "node", "2+2")],
            ..ImpactTestPlan::default()
        };
        let (narrowed, impact) = apply_impact_plan(spec("bun", &["test"]), &plan);
        assert_eq!(narrowed.args, ["test", "./src/math.test.ts", "-t", r"2\+2"]);
        assert!(impact.tests.is_some());
    }
}
