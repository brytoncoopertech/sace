//! Runner-owned test discovery and impact reporting.

use sace_engine::impact::{self, ImpactPolicy};
use sace_engine::{LanguageAdapter, ObjectStore, StoreError, TxHandle};
use sace_model::{ContainerId, SymbolId, SymbolVersion};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// One test symbol reverse-reachable from the seeds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImpactedTest {
    pub symbol_id: SymbolId,
    pub name: String,
    pub kind: String,
    pub language: String,
    pub container_id: ContainerId,
    pub path: String,
    /// `cargo`, `pytest`, `node`, `phpunit`, `go`, `quint` or `swift`.
    pub runner: String,
    /// Test names selecting this symbol's tests in `runner` (Rust test-module symbols carry one
    /// name per `#[test]` function in their body).
    pub filters: Vec<String>,
    /// Reverse-edge hops from the nearest seed (0 = the seed itself is a test).
    pub depth: usize,
}

/// Result of [`find_impacted_tests`].
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ImpactTestPlan {
    /// Reachable tests, sorted by `(path, name, symbol_id)`.
    pub tests: Vec<ImpactedTest>,
    pub visited_symbols: usize,
    /// `true`: selection is not provably sound, run the FULL suite (see `fallback_reason`).
    pub fallback_to_full: bool,
    pub fallback_reason: Option<String>,
    /// Runner (`cargo` / `pytest` / `node` / `phpunit` / `go` / `quint`) -> arguments to APPEND to
    /// that runner's command to run exactly the impacted tests (`cargo`: `-- name...` substring
    /// filters; `pytest`: `-k "a or b"`; `node`: `--test-name-pattern`; `phpunit`: `--filter`;
    /// `go`: `-run ^(TestA|TestB)$`; `quint`: `--match ^(runA|runB)$`; `swift`: `--filter Suite[./]method`). Quint also gets one
    /// `quint:<path>` entry per impacted module holding the whole `quint test` invocation
    /// (`test <path> --match ^(..)$`, see [`quint_file_filters`]).
    pub suggested_filters: BTreeMap<String, Vec<String>>,
}

/// Whether the runner conventions recognize a symbol as a test for edit policy.
pub fn is_test(symbol: &SymbolVersion, path: &str) -> bool {
    classify_test(symbol, path).is_some()
}

/// The test runner owning a test symbol and the names selecting it, or `None` when `sv` (in
/// the container at `path`) is not a test. A test whose names cannot be derived yields
/// `Some((runner, []))`. PHP tests keep the adapter's `Class::method` name as their
/// `phpunit --filter` name. Go tests are top-level `Test*` / `Benchmark*` / `Fuzz*` /
/// `Example*` functions in `*_test.go` (runner `go`). Quint tests are `run` definitions in a
/// `.qnt` module (runner `quint`, see [`quint_file_filters`]).
pub fn classify_test(sv: &SymbolVersion, path: &str) -> Option<(&'static str, Vec<String>)> {
    classify_test_with(None, sv, path)
}

/// [`classify_test`] that also asks `adapter` whether a JVM symbol under `src/test/` is a test
/// by its language's syntax ([`LanguageAdapter::is_test`], e.g. a `@Test` annotation): the
/// runner layer owns runner selection and test names, never language syntax.
pub fn classify_test_with(
    adapter: Option<&dyn LanguageAdapter>,
    sv: &SymbolVersion,
    path: &str,
) -> Option<(&'static str, Vec<String>)> {
    if !sv.alive {
        return None;
    }
    let ext = path.rsplit_once('.').map_or("", |(_, e)| e);
    let file = path.rsplit('/').next().unwrap_or(path);
    let lang = sv.language.to_ascii_lowercase();
    if lang == "rust" || ext == "rs" {
        return rust_test_names(sv).map(|n| ("cargo", n));
    }
    if lang == "python" || ext == "py" {
        let stem = file.strip_suffix(".py").unwrap_or(file);
        let test_file = file == "tests.py" || stem.starts_with("test_") || stem.ends_with("_test");
        let named = sv.display_name.starts_with("test") || sv.display_name.starts_with("Test");
        return (test_file && named).then(|| ("pytest", vec![sv.display_name.clone()]));
    }
    if lang == "php" || ext == "php" {
        let test_file =
            file.ends_with("Test.php") || path.starts_with("tests/") || path.contains("/tests/");
        return (test_file && is_phpunit_test(sv))
            .then(|| ("phpunit", vec![sv.display_name.clone()]));
    }
    if lang == "go" || ext == "go" {
        if !file.ends_with("_test.go") {
            return None;
        }
        return go_test_name(sv).map(|name| ("go", vec![name]));
    }
    if matches!(ext, "java" | "kt" | "groovy" | "scala")
        && (path.starts_with("src/test/") || path.contains("/src/test/"))
        && (sv.kind == "test"
            || matches!(sv.kind.as_str(), "class" | "struct" | "object")
            || adapter.is_some_and(|adapter| adapter.is_test(sv)))
    {
        return Some(("gradle", vec![sv.display_name.clone()]));
    }
    if matches!(ext, "m" | "mm")
        && sv.display_name.contains("test")
        && path.split('/').any(|p| p.ends_with("Tests"))
    {
        return Some(("xcode", vec![sv.display_name.clone()]));
    }
    if lang == "quint" || ext == "qnt" {
        return quint_test_names(sv).map(|names| ("quint", names));
    }
    if lang == "swift" || ext == "swift" {
        return swift_test_names(sv, path).map(|names| ("swift", names));
    }
    let js = matches!(
        ext,
        "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs"
    ) || lang.contains("script");
    if js {
        if sv.kind == "test" {
            return Some(("node", vec![sv.display_name.clone()]));
        }
        if !is_js_test_path(path) {
            return None;
        }
        return js_test_name(&sv.body).map(|n| ("node", n.into_iter().collect()));
    }
    None
}

/// Whether editing the file at `path` can change what ANY test observes (manifest, build
/// script, test configuration).
pub fn is_fallback_path(path: &str) -> bool {
    crate::runner_port::is_global_input(path)
}

/// Ready-to-append runner arguments for `names` (see [`ImpactTestPlan::suggested_filters`]).
pub fn runner_filter_args(runner: &str, names: &BTreeSet<String>) -> Vec<String> {
    let alternation = || {
        names
            .iter()
            .map(|n| regex_escape(n))
            .collect::<Vec<_>>()
            .join("|")
    };
    match runner {
        "cargo" => std::iter::once("--".to_string())
            .chain(names.iter().cloned())
            .collect(),
        "pytest" => vec![
            "-k".to_string(),
            names.iter().cloned().collect::<Vec<_>>().join(" or "),
        ],
        "node" => vec!["--test-name-pattern".to_string(), alternation()],
        "phpunit" => vec!["--filter".to_string(), alternation()],
        // Anchored, so `TestA` never also selects `TestAB` (`go test` matches substrings).
        "go" => vec!["-run".to_string(), format!("^({})$", alternation())],
        // `cargo nextest run -E`: the whole test name, top-level or module-nested (`a::b::name`),
        // never a `name_suffix` lookalike.
        "nextest" => vec![
            "-E".to_string(),
            format!("test(/^(.*::)?({})$/)", alternation()),
        ],
        // `quint test --match` is an unanchored JS regex: anchor it.
        "quint" => vec!["--match".to_string(), format!("^({})$", alternation())],
        // `swift test --filter` matches `<Target>.<Suite>/<method>` (XCTest) and
        // `<Module>.<Suite>/<method>()` (Swift Testing): `Suite.method` becomes `Suite[./]method`.
        "swift" => vec![
            "--filter".to_string(),
            names
                .iter()
                .map(|n| swift_filter_regex(n))
                .collect::<Vec<_>>()
                .join("|"),
        ],
        _ => Vec::new(),
    }
}

/// Per-file `quint test` invocations of the impacted Quint `run` tests in `tests`: key
/// `quint:<path>` -> `["test", <path>, "--match", "^(run_a|run_b)$"]`. `quint test` takes ONE
/// input file, so (unlike the plain `quint` entry of [`ImpactTestPlan::suggested_filters`],
/// which only carries `--match`) each impacted `.qnt` module gets its own command.
pub fn quint_file_filters(tests: &[ImpactedTest]) -> BTreeMap<String, Vec<String>> {
    let mut by_file: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    for t in tests.iter().filter(|t| t.runner == "quint") {
        by_file
            .entry(t.path.as_str())
            .or_default()
            .extend(t.filters.iter().cloned());
    }
    by_file
        .into_iter()
        .filter(|(_, names)| !names.is_empty())
        .map(|(path, names)| {
            let mut args = vec!["test".to_string(), path.to_string()];
            args.extend(runner_filter_args("quint", &names));
            (format!("quint:{path}"), args)
        })
        .collect()
}

pub(crate) fn regex_escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if "\\.^$|?*+()[]{}/".contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// Rust test names in `sv`: `[display_name]` for a test function, every function under a test
/// attribute for a test-bearing module / macro call (`mod tests`, `proptest! { .. }`).
fn rust_test_names(sv: &SymbolVersion) -> Option<Vec<String>> {
    let fns = rust_attributed_fns(&sv.body);
    if fns.is_empty() {
        return None;
    }
    if sv.kind == "function" {
        return Some(vec![sv.display_name.clone()]);
    }
    let names: BTreeSet<String> = fns.into_iter().flatten().collect();
    Some(names.into_iter().collect())
}

/// One entry per test attribute in `body`: the name of the next `fn` after it (`None` when none
/// follows).
fn rust_attributed_fns(body: &str) -> Vec<Option<String>> {
    let mut out = Vec::new();
    let mut rest = body;
    while let Some(at) = rest.find("#[") {
        let after = &rest[at + 2..];
        let end = after.find([']', '(']).unwrap_or(after.len());
        let path: String = after[..end]
            .chars()
            .filter(|c| !c.is_whitespace())
            .collect();
        rest = &after[end..];
        let last = path.rsplit("::").next().unwrap_or(&path);
        let is_test = last == "test"
            || last == "rstest"
            || last == "test_case"
            || last == "wasm_bindgen_test"
            || last == "quickcheck";
        if is_test {
            out.push(next_fn_name(rest));
        }
    }
    out
}

/// Identifier after the next `fn ` keyword in `text`.
fn next_fn_name(text: &str) -> Option<String> {
    let mut search = text;
    loop {
        let at = search.find("fn ")?;
        let boundary = at == 0
            || !search[..at]
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_');
        let tail = &search[at + 3..];
        if boundary {
            let name: String = tail
                .trim_start()
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            return (!name.is_empty()).then_some(name);
        }
        search = tail;
    }
}

/// `Some({name})` for a top-level `test(` / `it(` / `describe(` / `suite(` call (optionally
/// `await` / `void` prefixed, or a `.only` / `.skip` variant) whose first argument is a string
/// literal; `Some({})` for such a call without a literal name; `None` for anything else.
fn js_test_name(body: &str) -> Option<BTreeSet<String>> {
    let mut text = body.trim_start();
    for prefix in ["await ", "void "] {
        text = text.strip_prefix(prefix).unwrap_or(text).trim_start();
    }
    let callee_len = text
        .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(text.len());
    let callee = &text[..callee_len];
    let base = callee.split('.').next().unwrap_or(callee);
    if !matches!(base, "test" | "it" | "describe" | "suite") {
        return None;
    }
    let args = text[callee_len..]
        .trim_start()
        .strip_prefix('(')?
        .trim_start();
    let mut names = BTreeSet::new();
    if let Some(quote) = args
        .chars()
        .next()
        .filter(|q| matches!(q, '"' | '\'' | '`'))
    {
        let lit = &args[quote.len_utf8()..];
        if let Some(end) = lit.find(quote) {
            let name = &lit[..end];
            if !name.is_empty() && !name.contains("${") {
                names.insert(name.to_string());
            }
        }
    }
    Some(names)
}

/// The `go test -run` name of Go symbol `sv` (in a `*_test.go` file) when it is a function `go
/// test` runs: a top-level (receiver-less) `func` named `Test` / `Benchmark` / `Fuzz` /
/// `Example` optionally followed by a name that does not start with a lowercase letter
/// (`TestFoo`, `Test_foo`, `Test`; never `Testify`). Qualified display names (`pkg.TestFoo`)
/// keep their last segment. Testify suite methods (`func (s *S) TestX`) are not selectable by
/// `-run` alone, so they yield `None` (a seed there falls back via its test-file path).
fn go_test_name(sv: &SymbolVersion) -> Option<String> {
    if sv.kind == "method" {
        return None;
    }
    let name = sv
        .display_name
        .rsplit('.')
        .next()
        .unwrap_or(&sv.display_name);
    let named = ["Test", "Benchmark", "Fuzz", "Example"]
        .iter()
        .any(|prefix| {
            name.strip_prefix(prefix)
                .is_some_and(|rest| !rest.starts_with(|c: char| c.is_lowercase()))
        });
    if !named {
        return None;
    }
    let mut rest = sv.body.as_str();
    while let Some(at) = rest.find("func") {
        let tail = &rest[at + "func".len()..];
        let boundary = rest[..at]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
        let declared = tail
            .strip_prefix(char::is_whitespace)
            .map(str::trim_start)
            .and_then(|t| t.strip_prefix(name))
            .is_some_and(|t| t.trim_start().starts_with('('));
        if boundary && declared {
            return Some(name.to_string());
        }
        rest = tail;
    }
    None
}

/// `quint test --match` names of a Quint `run` definition (`kind == "run"`): `[run_name]`, or
/// `[]` (no derivable filter: the plan then falls back to a full run) when the name is not a
/// plain Quint identifier. `None` for every other Quint declaration (`val`, `def`, `action`, ...).
fn quint_test_names(sv: &SymbolVersion) -> Option<Vec<String>> {
    if sv.kind != "run" {
        return None;
    }
    let name = sv
        .display_name
        .rsplit("::")
        .next()
        .unwrap_or(&sv.display_name);
    let ident = name
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    Some(if ident {
        vec![name.to_string()]
    } else {
        Vec::new()
    })
}

/// The self type and trait names of a Rust `impl` symbol (`impl_Trait_for_Type` / `impl_Type`).
pub(crate) fn impl_type_names(display_name: &str) -> Vec<&str> {
    let Some(rest) = display_name.strip_prefix("impl_") else {
        return Vec::new();
    };
    match rest.split_once("_for_") {
        Some((tr, ty)) => vec![tr.strip_prefix("not_").unwrap_or(tr), ty],
        None => vec![rest],
    }
}

/// Whether the PHP symbol `sv` (in a test file) is a method `PHPUnit` runs as a test: named
/// `test*` (`test_x` / `testX`) or marked `#[Test]` / `@test`, and declared public and
/// non-static. Accepts both qualified (`ClassName::test_x`, as the PHP adapter emits) and bare
/// method names.
fn is_phpunit_test(sv: &SymbolVersion) -> bool {
    let qualified = sv.display_name.rsplit_once("::");
    let method = sv.kind == "method" || (sv.kind == "function" && qualified.is_some());
    if !method {
        return false;
    }
    let short = qualified.map_or(sv.display_name.as_str(), |(_, m)| m);
    let named = short.starts_with("test");
    let marked = has_php_test_marker(&sv.body) || has_php_test_marker(&sv.doc);
    if !(named || marked) {
        return false;
    }
    // No parsable declaration: trust the name / marker (a filter naming no test is harmless).
    php_method_modifiers(&sv.body, short).is_none_or(|mods| {
        !mods.iter().any(|m| {
            matches!(
                m.to_ascii_lowercase().as_str(),
                "private" | "protected" | "static" | "abstract"
            )
        })
    })
}

/// Whether `text` carries a `PHPUnit` test marker: an `@test` docblock tag (not `@testdox` /
/// `@testWith`) or a `#[Test]` attribute (also `#[\PHPUnit\Framework\Attributes\Test]` and
/// grouped `#[Test, Group('x')]`).
fn has_php_test_marker(text: &str) -> bool {
    let tag = text.match_indices("@test").any(|(at, tag)| {
        text.get(at + tag.len()..)
            .and_then(|rest| rest.chars().next())
            .is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '_'))
    });
    tag || text.split("#[").skip(1).any(|group| {
        group
            .split(']')
            .next()
            .unwrap_or_default()
            .split(',')
            .any(|item| {
                let item = item.trim();
                let leaf = item.rsplit('\\').next().unwrap_or(item);
                leaf == "Test" || leaf.starts_with("Test(")
            })
    })
}

/// The modifier keywords (`public`, `static`, ...) of the `function name(` declaration in the
/// PHP `body` (only its header, never closures in the method body), or `None` when `body`
/// declares no such function.
fn php_method_modifiers<'a>(body: &'a str, name: &str) -> Option<Vec<&'a str>> {
    let mut rest = body;
    while let Some((head, tail)) = rest.split_once("function") {
        let decl = tail.trim_start().trim_start_matches('&').trim_start();
        let declares = decl
            .strip_prefix(name)
            .is_some_and(|after| after.trim_start().starts_with('('));
        if declares {
            let start = head
                .rfind(['\n', ']', '/', ';', '{', '}'])
                .map_or(0, |i| i + 1);
            return Some(
                head.get(start..)
                    .unwrap_or_default()
                    .split_whitespace()
                    .collect(),
            );
        }
        rest = tail;
    }
    None
}

/// Whether `path` names a test file or lives under a test directory (`tests/`, `test/`,
/// `__tests__/`, `*Test.php`, `*_test.*`, `*_spec.*`, `*.test.*`, `*.spec.*`, `test_*.py`,
/// `tests.rs`). A seed there selecting no test fails safe (see [`find_impacted_tests`]).
/// Swift test names in `sv` (in the container at `path`), as `swift test --filter` names
/// (`Suite.method` when the adapter qualifies the method, `::` / `/` separators normalized to
/// `.`, any `(..)` signature suffix dropped): a Swift Testing `@Test` function / method (any
/// file), an `XCTestCase` `func test*()` instance method without parameters (test files only),
/// or a test-bearing type (an `XCTestCase` subclass, an `@Suite`, a type declaring `@Test`
/// functions, or a test-file type / extension declaring `XCTest` methods), which selects all of
/// its tests by its own name. `None` for anything else.
fn swift_test_names(sv: &SymbolVersion, path: &str) -> Option<Vec<String>> {
    let raw = sv.display_name.split('(').next().unwrap_or_default().trim();
    let name = raw.replace("::", ".").replace('/', ".");
    if name.is_empty() {
        return None;
    }
    let header = sv.body.split('{').next().unwrap_or_default();
    let test_file = is_test_path(path);
    let is_test = match sv.kind.as_str() {
        "function" | "method" => {
            let short = name.rsplit('.').next().unwrap_or_default();
            has_swift_attr(header, "Test")
                || has_swift_attr(&sv.doc, "Test")
                || (test_file && short.starts_with("test") && swift_xctest_method(&sv.body, short))
        }
        "class" | "struct" | "actor" | "enum" | "extension" => {
            let xctest_case = header
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|word| word == "XCTestCase");
            xctest_case
                || has_swift_attr(header, "Suite")
                || has_swift_attr(&sv.doc, "Suite")
                || has_swift_attr(&sv.body, "Test")
                || (test_file && swift_declares_xctest(&sv.body))
        }
        _ => false,
    };
    is_test.then(|| vec![name])
}

/// Whether `text` carries the Swift attribute `@<attr>` (bare or with arguments, e.g.
/// `@Test("adds", .tags(.fast))`), never a longer identifier such as `@TestFixture`.
fn has_swift_attr(text: &str, attr: &str) -> bool {
    let needle = format!("@{attr}");
    text.match_indices(needle.as_str()).any(|(at, m)| {
        text.get(at + m.len()..)
            .and_then(|rest| rest.chars().next())
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_'))
    })
}

/// Whether the `func name(` declaration in the Swift `body` is one `XCTest` runs: no
/// parameters and no `static` / `class` / `private` / `fileprivate` modifier. `true` when `body`
/// declares no such function (trust the name: a filter naming no test is harmless).
fn swift_xctest_method(body: &str, name: &str) -> bool {
    let mut rest = body;
    while let Some((head, tail)) = rest.split_once("func ") {
        rest = tail;
        let Some(params) = tail
            .trim_start()
            .strip_prefix(name)
            .and_then(|after| after.trim_start().strip_prefix('('))
        else {
            continue;
        };
        let start = head.rfind(['\n', ';', '{', '}', ')']).map_or(0, |i| i + 1);
        let excluded = head
            .get(start..)
            .unwrap_or_default()
            .split_whitespace()
            .any(|m| matches!(m, "static" | "class" | "private" | "fileprivate"));
        return !excluded && params.trim_start().starts_with(')');
    }
    true
}

/// Whether the Swift type `body` declares an `XCTest` method (`func test*()`, see
/// [`swift_xctest_method`]).
fn swift_declares_xctest(body: &str) -> bool {
    body.split("func ").skip(1).any(|tail| {
        let name: String = tail
            .trim_start()
            .chars()
            .take_while(|c| c.is_alphanumeric() || *c == '_')
            .collect();
        name.starts_with("test") && swift_xctest_method(body, &name)
    })
}

/// The `swift test --filter` regex selecting the Swift test `name` (`Suite.method`): each
/// `.`-separated segment escaped and joined by `[./]`, so it matches both the `XCTest`
/// specifier `<Target>.Suite/method` and the Swift Testing id `<Module>.Suite/method()`.
fn swift_filter_regex(name: &str) -> String {
    name.split('.')
        .map(regex_escape)
        .collect::<Vec<_>>()
        .join("[./]")
}

/// Whether `path` names a test file or lives under a test directory (`tests/`, `test/`,
/// `__tests__/`, `*Test.php`, `*_test.*`, `*_spec.*`, `*.test.*`, `*.spec.*`, `test_*.py`,
/// `tests.rs`). A seed there selecting no test fails safe (see [`find_impacted_tests`]).
fn is_test_path(path: &str) -> bool {
    let file = path.rsplit('/').next().unwrap_or(path);
    let (stem, ext) = file.split_once('.').unwrap_or((file, ""));
    let in_test_dir = path
        .split('/')
        .rev()
        .skip(1)
        .any(|dir| matches!(dir, "tests" | "test" | "__tests__"));
    in_test_dir
        || file.ends_with("Test.php")
        || file.contains(".test.")
        || file.contains(".spec.")
        || stem.ends_with("_test")
        || stem.ends_with("_spec")
        || stem == "tests"
        || (ext == "py" && (stem.starts_with("test_") || stem == "tests"))
        || (ext == "swift" && is_swift_test_path(path, stem))
}

/// Whether the Swift file `path` (file stem `stem`) is test code: `*Tests.swift` /
/// `*Test.swift`, or under a `SwiftPM` / Xcode test target directory (`Tests/`, `*Tests/`).
fn is_swift_test_path(path: &str, stem: &str) -> bool {
    stem.ends_with("Tests")
        || stem.ends_with("Test")
        || path
            .split('/')
            .rev()
            .skip(1)
            .any(|dir| dir.ends_with("Tests"))
}

pub(crate) fn is_js_test_path(path: &str) -> bool {
    let file = path.rsplit('/').next().unwrap_or(path);
    [".test.", ".spec.", "_test.", "_spec."]
        .iter()
        .any(|part| file.contains(part))
        || file
            .split_once('.')
            .is_some_and(|(stem, _)| matches!(stem, "test" | "spec"))
        || path.split('/').any(|p| p == "__tests__")
}

/// Suite path ownership, including the invocation working directory.
#[derive(Debug, Clone, Default)]
pub(crate) struct SuiteScope {
    pub cwd: String,
    pub matches: Vec<String>,
    pub(crate) allow_opaque: bool,
}

impl SuiteScope {
    pub(crate) fn contains(&self, path: &str) -> bool {
        (self.cwd.is_empty()
            || self.cwd == "."
            || path
                .strip_prefix(&self.cwd)
                .is_some_and(|p| p.starts_with('/')))
            && (self.matches.is_empty()
                || self.matches.iter().any(|glob| {
                    sace_adapter_text::pattern::Pattern::parse(glob)
                        .is_ok_and(|pattern| pattern.matches(path))
                }))
    }
}

/// Runner conventions over `scopes`, with the adapter's test syntax and probe markers.
struct SuitePolicy<'a> {
    scopes: &'a [SuiteScope],
    adapter: &'a dyn LanguageAdapter,
}

impl SuitePolicy<'_> {
    /// Whether a suite's `match` globs make `path` a configured test file. Rust sources never
    /// are: a Rust test is exactly a test-attributed function ([`classify_test_with`]), so a
    /// suite glob over `crates/**/*.rs` adds no opaque tests and keeps library code library code.
    fn suite_file(&self, path: &str) -> bool {
        !crate::runner_port::has_ext(path, &["rs"])
            && self
                .scopes
                .iter()
                .any(|scope| !scope.matches.is_empty() && scope.contains(path))
    }
}

impl ImpactPolicy for SuitePolicy<'_> {
    fn test_names(&self, sv: &SymbolVersion, path: &str) -> Option<Vec<String>> {
        if !sv.alive {
            return None;
        }
        if let Some((_, names)) = classify_test_with(Some(self.adapter), sv, path) {
            return Some(names);
        }
        if self.suite_file(path) {
            // Configured test files can contain dynamic or adapter-opaque tests. An empty list
            // requires the runner to fall back unless it can select the entire file.
            if crate::runner_port::has_ext(path, &["py"])
                && (sv.display_name.starts_with("test") || sv.display_name.starts_with("Test"))
            {
                return Some(vec![sv.display_name.clone()]);
            }
            if crate::runner_port::is_js_source(path)
                && let Some(names) = js_test_name(&sv.body)
            {
                return Some(names.into_iter().collect());
            }
            if self
                .scopes
                .iter()
                .any(|scope| scope.allow_opaque && scope.contains(path))
            {
                return Some(Vec::new());
            }
        }
        None
    }

    fn opaque_expansion(&self, sv: &SymbolVersion, is_test: bool) -> bool {
        sv.kind == "macro"
            || sv.body.contains("#[proc_macro")
            || (sv.kind == "macro_call" && !is_test)
    }

    fn global_input(&self, path: &str) -> bool {
        is_fallback_path(path)
    }

    fn test_path(&self, path: &str) -> bool {
        is_test_path(path) || self.suite_file(path)
    }

    fn probe_markers(&self) -> Vec<String> {
        self.adapter.test_probe_markers()
    }

    fn structural_types<'a>(&self, symbol: &'a SymbolVersion) -> Vec<&'a str> {
        if symbol.kind == "impl" {
            impl_type_names(&symbol.display_name)
        } else {
            Vec::new()
        }
    }

    /// Crate-visible Rust library items (`pub`), plus every `impl`: a trait impl adds methods to
    /// a type whatever its own visibility says.
    fn external_scope<'a>(&self, sv: &SymbolVersion, path: &'a str) -> Option<&'a str> {
        (sv.alive
            && (self.adapter.is_public(sv) || sv.kind == "impl")
            && (sv.language == "rust" || crate::runner_port::has_ext(path, &["rs"])))
        .then(|| crate::rust_cross_crate::rust_src_package(path))
        .flatten()
    }

    fn external_gap(
        &self,
        store: &dyn ObjectStore,
        snapshot: &str,
        scopes: &BTreeMap<String, Vec<SymbolVersion>>,
        visited: &BTreeSet<SymbolId>,
    ) -> Result<Option<String>, StoreError> {
        crate::rust_cross_crate::cross_crate_gap(store, snapshot, scopes, visited)
    }
}

fn report(plan: impact::ImpactTestPlan, allow_file_selection: bool) -> ImpactTestPlan {
    let mut result = ImpactTestPlan {
        visited_symbols: plan.visited_symbols,
        fallback_to_full: plan.fallback_to_full,
        fallback_reason: plan.fallback_reason,
        tests: plan
            .tests
            .into_iter()
            .map(|t| ImpactedTest {
                runner: String::new(),
                symbol_id: t.symbol_id,
                name: t.name,
                kind: t.kind,
                language: t.language,
                container_id: t.container_id,
                path: t.path,
                filters: t.test_names,
                depth: t.depth,
            })
            .collect(),
        suggested_filters: BTreeMap::new(),
    };
    for t in &mut result.tests {
        t.runner = crate::runner_port::default_owner(&t.path, &t.language).to_owned();
    }
    if !allow_file_selection
        && !result.fallback_to_full
        && let Some(test) = result.tests.iter().find(|t| t.filters.is_empty())
    {
        result.fallback_to_full = true;
        result.fallback_reason = Some(format!(
            "cannot derive a `{}` filter for test `{}` in `{}`",
            test.runner, test.name, test.path
        ));
    }
    let mut by_runner: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for t in result.tests.iter().filter(|test| !test.filters.is_empty()) {
        by_runner
            .entry(t.runner.clone())
            .or_default()
            .extend(t.filters.iter().cloned());
    }
    result.suggested_filters = by_runner
        .iter()
        .map(|(runner, names)| (runner.clone(), runner_filter_args(runner, names)))
        .collect();
    result
        .suggested_filters
        .extend(quint_file_filters(&result.tests));
    result
}

pub(crate) fn find_impacted_tests(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    snapshot: &str,
    symbols: &BTreeSet<SymbolId>,
    containers: &BTreeSet<ContainerId>,
) -> Result<ImpactTestPlan, StoreError> {
    find_with_suites(store, adapter, snapshot, symbols, containers, &[])
}

pub(crate) fn find_with_suites(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    snapshot: &str,
    symbols: &BTreeSet<SymbolId>,
    containers: &BTreeSet<ContainerId>,
    scopes: &[SuiteScope],
) -> Result<ImpactTestPlan, StoreError> {
    let policy = SuitePolicy { scopes, adapter };
    impact::find_impacted_tests(store, snapshot, symbols, containers, &policy)
        .map(|plan| report(plan, false))
}

/// Impacted tests of committed `snapshot` (seeded by `symbols` and the members of
/// `containers`) under the runner and `match` scopes of `suites`, rooted at the checkout `root`.
pub fn find_impacted_tests_for_suites(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    snapshot: &str,
    symbols: &BTreeSet<SymbolId>,
    containers: &BTreeSet<ContainerId>,
    suites: &[crate::repo_config::ResolvedSuite],
    root: Option<&std::path::Path>,
) -> Result<ImpactTestPlan, StoreError> {
    let scopes: Vec<_> = suites
        .iter()
        .map(|suite| crate::runner_port::suite_scope(suite, root))
        .collect();
    find_with_suites(store, adapter, snapshot, symbols, containers, &scopes)
}

/// Whether suite `suite` covers repo-relative `path`: inside its `cwd` and, when it declares
/// `match` globs, matched by one of them.
pub fn suite_covers(
    suite: &crate::repo_config::ResolvedSuite,
    path: &str,
    root: Option<&std::path::Path>,
) -> bool {
    crate::runner_port::suite_scope(suite, root).contains(path)
}

pub(crate) fn find_impacted_tests_in_tx(
    store: &dyn ObjectStore,
    adapter: &dyn LanguageAdapter,
    tx: &TxHandle,
    symbols: &BTreeSet<SymbolId>,
    scopes: &[SuiteScope],
) -> Result<ImpactTestPlan, StoreError> {
    let policy = SuitePolicy { scopes, adapter };
    impact::find_impacted_tests_in_tx(store, tx, symbols, &policy)
        .map(|plan| report(plan, !scopes.is_empty()))
}

/// Test stand-in for a polyglot router of sidecar languages: each symbol answers with its
/// language's [`sace_adapter_stdio::conventions`], and the probe is their union.
#[cfg(test)]
pub(crate) struct SidecarConventions;

#[cfg(test)]
impl LanguageAdapter for SidecarConventions {
    fn language(&self) -> &'static str {
        "polyglot"
    }
    fn soundness_mode(&self) -> sace_engine::SoundnessMode {
        sace_engine::SoundnessMode::DynamicPartial
    }
    fn compute_derived_writes(
        &self,
        _: &sace_model::Snapshot,
        _: &BTreeMap<SymbolId, SymbolVersion>,
    ) -> BTreeMap<SymbolId, SymbolVersion> {
        BTreeMap::new()
    }
    fn classify_compat(
        &self,
        _: &sace_model::Contract,
        _: &sace_model::Contract,
    ) -> sace_engine::CompatClass {
        sace_engine::CompatClass::Unknown
    }
    fn impacted(&self, _: &sace_model::Snapshot, _: &SymbolId) -> BTreeSet<SymbolId> {
        BTreeSet::new()
    }
    fn validate_scoped(
        &self,
        _: &sace_model::Snapshot,
        _: &BTreeSet<SymbolId>,
    ) -> Result<(), Vec<sace_model::Diagnostic>> {
        Ok(())
    }
    fn project_container(
        &self,
        _: &sace_model::Snapshot,
        _: &ContainerId,
    ) -> Result<sace_model::ProjectedContainer, String> {
        Err("not projected".into())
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
        [
            "rust",
            "typescript",
            "python",
            "go",
            "php",
            "swift",
            "java",
            "quint",
        ]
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
    use super::*;
    use sace_engine::MemoryStore;
    use sace_engine::impact::MAX_IMPACT_VISITED;
    use sace_model::{Container, Contract, DependencyEdge, EdgeKind, Snapshot};

    #[test]
    fn suite_globs_include_custom_javascript_files_and_pytest_tests_py() {
        let root = sym(
            "root",
            "src",
            "python",
            "function",
            "load",
            "def load(): pass",
            &[],
        );
        let python = sym(
            "py",
            "pyfile",
            "python",
            "function",
            "test_load",
            "def test_load(): load()",
            &["root"],
        );
        let js = sym(
            "custom",
            "jsfile",
            "typescript",
            "expression",
            "registration",
            "test('loads metadata', load)",
            &["root"],
        );
        let snap = snapshot(
            &[
                ("src", "python", "src/load.py"),
                ("pyfile", "python", "backend/tests.py"),
                ("jsfile", "typescript", "frontend/qa/load.ts"),
            ],
            vec![root, python, js],
        );
        let (store, head) = MemoryStore::init_with_root(snap, "main");
        let snap = store.get_commit(&head).unwrap().snapshot_id;
        let scope = SuiteScope {
            cwd: "frontend".into(),
            matches: vec!["frontend/qa/**/*.ts".into()],
            allow_opaque: true,
        };
        let plan = find_with_suites(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["root"]),
            &BTreeSet::new(),
            &[scope],
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(
            plan.tests
                .iter()
                .map(|t| (t.path.as_str(), t.filters[0].as_str()))
                .collect::<Vec<_>>(),
            [
                ("backend/tests.py", "test_load"),
                ("frontend/qa/load.ts", "loads metadata")
            ]
        );
    }

    #[test]
    fn opaque_suite_helpers_still_check_unresolved_callers() {
        let helper = sym(
            "helper",
            "a",
            "typescript",
            "function",
            "makeUser",
            "function makeUser() {}",
            &[],
        );
        let reachable = sym(
            "known",
            "a",
            "typescript",
            "test",
            "known",
            "test('known', makeUser)",
            &["helper"],
        );
        let mut hidden = sym(
            "hidden",
            "b",
            "typescript",
            "test",
            "hidden",
            "test('hidden', makeUser)",
            &[],
        );
        hidden.refs.insert(DependencyEdge {
            to: "makeUser".into(),
            kind: EdgeKind::Unresolved,
        });
        let (store, snap) = store_of(snapshot(
            &[
                ("a", "typescript", "qa/a.test.ts"),
                ("b", "typescript", "qa/b.test.ts"),
            ],
            vec![helper, reachable, hidden],
        ));
        let scope = SuiteScope {
            cwd: "qa".into(),
            matches: vec!["qa/**/*.ts".into()],
            allow_opaque: true,
        };
        let plan = find_with_suites(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["helper"]),
            &BTreeSet::new(),
            &[scope],
        )
        .unwrap();
        assert!(
            plan.fallback_reason
                .as_deref()
                .is_some_and(|why| why.contains("unresolved") && why.contains("makeUser")),
            "{plan:?}"
        );
    }

    #[test]
    fn runner_discovery_recognizes_bare_and_underscore_names_and_root_gradle_tests() {
        let js = sym(
            "test",
            "c",
            "typescript",
            "expression",
            "call",
            "test('runs', f)",
            &[],
        );
        for file in ["qa/router_spec.ts", "qa/test.js", "qa/spec.js", "test.ts"] {
            assert!(classify_test(&js, file).is_some(), "{file}");
        }
        let java = sym(
            "jvm",
            "j",
            "java",
            "class",
            "SmokeTest",
            "class SmokeTest {}",
            &[],
        );
        assert_eq!(
            classify_test(&java, "src/test/java/SmokeTest.java")
                .unwrap()
                .0,
            "gradle"
        );
    }

    #[test]
    fn policy_callback_protects_runner_tests_and_allows_production_test_prefixed_names() {
        use sace_engine::CommitEngine;
        use sace_model::{CallerPolicyScope, RepoPolicy};
        let policy = RepoPolicy {
            deny_test_weakening: true,
            ..RepoPolicy::default()
        };
        for (attribute, name, denied) in [
            ("#[rstest]\n", "case", true),
            ("#[test_case(1)]\n", "case", true),
            ("#[wasm_bindgen_test]\n", "case", true),
            ("#[quickcheck]\n", "case", true),
            ("", "testConnection", false),
        ] {
            let body = format!("{attribute}fn {name}() {{ assert!(true); }}");
            let before = sym("sym", "lib", "rust", "function", name, &body, &[]);
            let (mut store, snap) = store_of(snapshot(
                &[("lib", "rust", "src/lib.rs")],
                vec![before.clone()],
            ));
            let mut engine = CommitEngine::new(1);
            let tx_id = engine.begin_tx(&mut store, "agent", "main").unwrap();
            let tx = engine.active_tx(tx_id).unwrap();
            let mut after = before;
            after.body = if denied {
                format!("#[ignore]\n{body}")
            } else {
                format!("fn {name}() {{}}")
            };
            // `#[ignore]` is the Rust adapter's test-disabling marker; runner conventions
            // (`is_test`) recognize the test attributes.
            let result = CommitEngine::check_commit_policy_with_adapter(
                &store,
                tx,
                &snap,
                &BTreeMap::from([("sym".into(), after)]),
                &policy,
                &CallerPolicyScope::unrestricted_admin(),
                is_test,
                Some(&SidecarConventions),
            );
            assert_eq!(
                matches!(result, Err(sace_engine::CommitError::PolicyDenied(_))),
                denied,
                "{attribute}: {result:?}"
            );
        }
    }

    fn sym(
        id: &str,
        ctr: &str,
        lang: &str,
        kind: &str,
        name: &str,
        body: &str,
        calls: &[&str],
    ) -> SymbolVersion {
        SymbolVersion {
            symbol_id: id.into(),
            alive: true,
            language: lang.into(),
            kind: kind.into(),
            display_name: name.into(),
            namespace: "value".into(),
            container_id: ctr.into(),
            parent_id: None,
            visibility: "pub".into(),
            body: body.into(),
            doc: String::new(),
            contract: Contract::new(lang, name),
            refs: calls
                .iter()
                .map(|t| DependencyEdge {
                    to: (*t).to_string(),
                    kind: EdgeKind::Calls,
                })
                .collect(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: format!("v_{id}"),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        }
    }

    fn snapshot(ctrs: &[(&str, &str, &str)], syms: Vec<SymbolVersion>) -> Snapshot {
        let mut snap = Snapshot::default();
        for (cid, lang, path) in ctrs {
            let mut c = Container::new(*cid, *lang, "module", *path, false);
            c.members = syms
                .iter()
                .filter(|s| s.container_id == *cid)
                .map(|s| s.symbol_id.clone())
                .collect();
            c.rehash();
            snap.containers.insert((*cid).to_string(), c);
        }
        for s in syms {
            snap.symbols.insert(s.symbol_id.clone(), s);
        }
        snap.compute_id();
        snap
    }

    fn store_of(snap: Snapshot) -> (MemoryStore, String) {
        let id = snap.snapshot_id.clone();
        (MemoryStore::init_with_root(snap, "main").0, id)
    }

    fn ids(items: &[&str]) -> BTreeSet<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    fn test_ids(plan: &ImpactTestPlan) -> Vec<&str> {
        plan.tests.iter().map(|t| t.symbol_id.as_str()).collect()
    }

    /// Two independent Rust modules + a 3-cycle (`a1 -> a2 -> a3 -> a1`) under `math_a`.
    fn rust_fixture() -> Snapshot {
        snapshot(
            &[
                ("c_ma", "rust", "src/math_a.rs"),
                ("c_mb", "rust", "src/math_b.rs"),
                ("c_ta", "rust", "tests/test_a.rs"),
                ("c_tb", "rust", "tests/test_b.rs"),
                ("c_mac", "rust", "src/macros.rs"),
            ],
            vec![
                sym(
                    "add_a",
                    "c_ma",
                    "rust",
                    "function",
                    "add_a",
                    "pub fn add_a() {}",
                    &[],
                ),
                sym(
                    "a1",
                    "c_ma",
                    "rust",
                    "function",
                    "a1",
                    "fn a1() {}",
                    &["add_a", "a3"],
                ),
                sym(
                    "a2",
                    "c_ma",
                    "rust",
                    "function",
                    "a2",
                    "fn a2() {}",
                    &["a1"],
                ),
                sym(
                    "a3",
                    "c_ma",
                    "rust",
                    "function",
                    "a3",
                    "fn a3() {}",
                    &["a2"],
                ),
                sym(
                    "mod_ta",
                    "c_ma",
                    "rust",
                    "mod",
                    "tests",
                    "#[cfg(test)]\nmod tests {\n    #[test]\n    fn deep_a() {}\n    #[tokio::test]\n    async fn deep_a_async() {}\n    fn helper() {}\n}",
                    &["a3"],
                ),
                sym(
                    "test_a",
                    "c_ta",
                    "rust",
                    "function",
                    "test_a",
                    "#[test]\nfn test_a() {}",
                    &["add_a"],
                ),
                sym(
                    "mul_b",
                    "c_mb",
                    "rust",
                    "function",
                    "mul_b",
                    "pub fn mul_b() {}",
                    &[],
                ),
                sym(
                    "test_b",
                    "c_tb",
                    "rust",
                    "function",
                    "test_b",
                    "#[test]\nfn test_b() {}",
                    &["mul_b"],
                ),
                sym(
                    "mk",
                    "c_mac",
                    "rust",
                    "macro",
                    "mk",
                    "macro_rules! mk { () => {} }",
                    &[],
                ),
            ],
        )
    }

    #[test]
    fn rust_suite_globs_over_sources_add_no_opaque_tests() {
        let (store, snap) = store_of(rust_fixture());
        let scope = SuiteScope {
            cwd: String::new(),
            matches: vec!["src/**/*.rs".into(), "tests/**/*.rs".into()],
            allow_opaque: true,
        };
        let plan = find_with_suites(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["add_a"]),
            &BTreeSet::new(),
            &[scope],
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["mod_ta", "test_a"]);
        // A seed in a matched library file that reaches no test selects nothing (no fallback).
        let (store, snap) = store_of(rust_fixture());
        let scope = SuiteScope {
            cwd: String::new(),
            matches: vec!["src/**/*.rs".into()],
            allow_opaque: true,
        };
        let plan = find_with_suites(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["a2"]),
            &BTreeSet::new(),
            &[scope],
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["mod_ta"]);
    }

    #[test]
    fn transitive_cycle_safe_bfs_selects_only_reachable_tests() {
        let (store, snap) = store_of(rust_fixture());
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["add_a"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        // add_a <- a1 <- a2 <- a3 <- a1 (cycle) and a3 <- mod tests; add_a <- test_a.
        assert_eq!(test_ids(&plan), ["mod_ta", "test_a"]);
        assert_eq!(plan.visited_symbols, 6);
        let deep = &plan.tests[0];
        assert_eq!(deep.filters, ["deep_a", "deep_a_async"]);
        assert_eq!(deep.depth, 4);
        assert_eq!(plan.tests[1].depth, 1);
        assert_eq!(
            plan.suggested_filters["cargo"],
            ["--", "deep_a", "deep_a_async", "test_a"]
        );
        assert!(!test_ids(&plan).contains(&"test_b"));

        let only_b = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["mul_b"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(test_ids(&only_b), ["test_b"]);
        assert_eq!(only_b.suggested_filters["cargo"], ["--", "test_b"]);
    }

    #[test]
    fn seed_containers_seed_all_members() {
        let (store, snap) = store_of(rust_fixture());
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &BTreeSet::new(),
            &ids(&["c_mb"]),
        )
        .unwrap();
        assert_eq!(test_ids(&plan), ["test_b"]);
    }

    #[test]
    fn multi_language_test_detection() {
        let py = sym(
            "p",
            "c",
            "python",
            "function",
            "test_parse",
            "def test_parse(): pass",
            &[],
        );
        assert_eq!(
            classify_test(&py, "pkg/test_io.py"),
            Some(("pytest", vec!["test_parse".to_string()]))
        );
        assert_eq!(
            classify_test(&py, "pkg/io_test.py").map(|t| t.0),
            Some("pytest")
        );
        assert_eq!(classify_test(&py, "pkg/io.py"), None);
        let helper = sym(
            "h",
            "c",
            "python",
            "function",
            "make_io",
            "def make_io(): pass",
            &[],
        );
        assert_eq!(classify_test(&helper, "pkg/test_io.py"), None);

        let ts = sym(
            "t",
            "c",
            "typescript",
            "initializer",
            "__init_3",
            "test(\"adds two\", () => {\n  assert.equal(add(1, 2), 3);\n});",
            &[],
        );
        assert_eq!(
            classify_test(&ts, "src/add.test.ts"),
            Some(("node", vec!["adds two".to_string()]))
        );
        let it = sym(
            "i",
            "c",
            "typescript",
            "initializer",
            "__init_4",
            "await it.only('spec it', async () => {});",
            &[],
        );
        assert_eq!(
            classify_test(&it, "src/add.spec.ts"),
            Some(("node", vec!["spec it".to_string()]))
        );
        assert_eq!(classify_test(&ts, "src/add.ts"), None);
        let dynamic = sym(
            "d",
            "c",
            "typescript",
            "initializer",
            "__init_5",
            "test(name, () => {});",
            &[],
        );
        assert_eq!(
            classify_test(&dynamic, "src/add.test.ts"),
            Some(("node", Vec::new()))
        );
        let kind_test = sym("k", "c", "typescript", "test", "renders", "", &[]);
        assert_eq!(
            classify_test(&kind_test, "src/x.ts").map(|t| t.0),
            Some("node")
        );

        let php = sym(
            "m",
            "c",
            "php",
            "method",
            "testCreatesUser",
            "public function testCreatesUser(): void {}",
            &[],
        );
        assert_eq!(
            classify_test(&php, "tests/Feature/UserTest.php"),
            Some(("phpunit", vec!["testCreatesUser".to_string()]))
        );
        let attr = sym(
            "m2",
            "c",
            "php",
            "method",
            "creates_user",
            "#[Test]\npublic function creates_user(): void {}",
            &[],
        );
        assert_eq!(
            classify_test(&attr, "tests/Unit/UserTest.php").map(|t| t.0),
            Some("phpunit")
        );
        let not_test = sym(
            "m3",
            "c",
            "php",
            "method",
            "store",
            "public function store() {}",
            &[],
        );
        assert_eq!(classify_test(&not_test, "tests/Unit/UserTest.php"), None);

        let rs_mod = sym(
            "r",
            "c",
            "rust",
            "mod",
            "tests",
            "#[cfg(test)]\nmod tests {\n    fn helper() {}\n}",
            &[],
        );
        assert_eq!(classify_test(&rs_mod, "src/lib.rs"), None);
        let prop = sym(
            "pp",
            "c",
            "rust",
            "macro_call",
            "__macro_2",
            "proptest! {\n    #[test]\n    fn roundtrip(x in 0..9u8) {}\n}",
            &[],
        );
        assert_eq!(
            classify_test(&prop, "src/lib.rs"),
            Some(("cargo", vec!["roundtrip".to_string()]))
        );

        let mut names = BTreeSet::new();
        names.insert("a.b".to_string());
        names.insert("c".to_string());
        assert_eq!(
            runner_filter_args("node", &names),
            ["--test-name-pattern", "a\\.b|c"]
        );
        assert_eq!(
            runner_filter_args("phpunit", &names),
            ["--filter", "a\\.b|c"]
        );
        assert_eq!(runner_filter_args("pytest", &names), ["-k", "a.b or c"]);
    }

    #[test]
    fn sound_fallback_on_macro_manifest_build_script_and_no_tests() {
        let (store, snap) = store_of(rust_fixture());
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["mk"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full);
        assert!(plan.fallback_reason.unwrap().contains("macro"));

        let build = snapshot(
            &[
                ("c_build", "rust", "build.rs"),
                ("c_t", "rust", "tests/t.rs"),
            ],
            vec![
                sym(
                    "main",
                    "c_build",
                    "rust",
                    "function",
                    "main",
                    "fn main() {}",
                    &[],
                ),
                sym(
                    "t",
                    "c_t",
                    "rust",
                    "function",
                    "t",
                    "#[test]\nfn t() {}",
                    &[],
                ),
            ],
        );
        let (store, snap) = store_of(build);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["main"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full);
        assert!(plan.fallback_reason.unwrap().contains("build.rs"));
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &BTreeSet::new(),
            &ids(&["c_build"]),
        )
        .unwrap();
        assert!(plan.fallback_to_full);
        assert!(is_fallback_path("crates/x/Cargo.toml"));
        assert!(is_fallback_path("composer.json") && is_fallback_path("web/tsconfig.json"));
        assert!(is_fallback_path("pkg/package.json") && is_fallback_path("tests/conftest.py"));
        assert!(!is_fallback_path("src/lib.rs"));

        let proc = snapshot(
            &[("c", "rust", "src/lib.rs"), ("c_t", "rust", "tests/t.rs")],
            vec![
                sym(
                    "d",
                    "c",
                    "rust",
                    "function",
                    "derive_x",
                    "#[proc_macro_derive(X)]\npub fn derive_x() {}",
                    &[],
                ),
                sym(
                    "t",
                    "c_t",
                    "rust",
                    "function",
                    "t",
                    "#[test]\nfn t() {}",
                    &[],
                ),
            ],
        );
        let (store, snap) = store_of(proc);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["d"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full);

        let no_tests = snapshot(
            &[("c", "rust", "src/lib.rs")],
            vec![sym("f", "c", "rust", "function", "f", "pub fn f() {}", &[])],
        );
        let (store, snap) = store_of(no_tests);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["f"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full);
        assert!(plan.fallback_reason.unwrap().contains("no test symbols"));

        // Tests exist but none is reachable: a sound empty plan, no fallback.
        let mut fx = rust_fixture();
        let lonely = sym(
            "lonely",
            "c_mb",
            "rust",
            "function",
            "lonely",
            "fn lonely() {}",
            &[],
        );
        fx.symbols.insert("lonely".into(), lonely);
        fx.compute_id();
        let (store, snap) = store_of(fx);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["lonely"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert!(plan.tests.is_empty() && plan.suggested_filters.is_empty());
        assert_eq!(plan.visited_symbols, 1);

        // The probe markers are the adapter's: one that reports none cannot prove the snapshot
        // holds tests, so the same plan fails safe to the full suite.
        let plan = find_impacted_tests(
            &store,
            &sace_adapter_text::TextAdapter::new(),
            &snap,
            &ids(&["lonely"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full, "{plan:?}");
        assert!(plan.fallback_reason.unwrap().contains("no test symbols"));
    }

    #[test]
    fn unresolved_edges_naming_a_visited_symbol_force_fallback() {
        let mut caller = sym(
            "c1",
            "c",
            "rust",
            "function",
            "caller",
            "fn caller() {}",
            &[],
        );
        caller.refs.insert(DependencyEdge {
            to: "other::add_a".into(),
            kind: EdgeKind::Unresolved,
        });
        let mut fx = rust_fixture();
        fx.symbols.insert("c1".into(), caller);
        fx.compute_id();
        let (store, snap) = store_of(fx);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["add_a"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full);
        assert!(plan.fallback_reason.unwrap().contains("add_a"));
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["mul_b"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
    }

    #[test]
    fn impl_seeds_reach_tests_through_the_self_type_and_parents() {
        let mut imp = sym(
            "imp",
            "c",
            "rust",
            "impl",
            "impl_S",
            "impl S { fn m(&self) {} }",
            &["helper"],
        );
        imp.refs.insert(DependencyEdge {
            to: "s".into(),
            kind: EdgeKind::TypeRef,
        });
        let mut user = sym(
            "t",
            "c_t",
            "rust",
            "function",
            "uses_s",
            "#[test]\nfn uses_s() {}",
            &[],
        );
        user.refs.insert(DependencyEdge {
            to: "s".into(),
            kind: EdgeKind::TypeRef,
        });
        let mut method = sym(
            "pm",
            "cp",
            "python",
            "method",
            "area",
            "def area(self): ...",
            &[],
        );
        method.parent_id = Some("cls".into());
        let py_test = sym(
            "pt",
            "cpt",
            "python",
            "function",
            "test_area",
            "def test_area(): ...",
            &["cls"],
        );
        let fx = snapshot(
            &[
                ("c", "rust", "src/s.rs"),
                ("c_t", "rust", "tests/t.rs"),
                ("cp", "python", "shapes.py"),
                ("cpt", "python", "test_shapes.py"),
            ],
            vec![
                sym("s", "c", "rust", "struct", "S", "pub struct S;", &[]),
                sym(
                    "helper",
                    "c",
                    "rust",
                    "function",
                    "helper",
                    "fn helper() {}",
                    &[],
                ),
                imp,
                user,
                sym(
                    "cls",
                    "cp",
                    "python",
                    "class",
                    "Shape",
                    "class Shape: ...",
                    &[],
                ),
                method,
                py_test,
            ],
        );
        let (store, snap) = store_of(fx);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["imp"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(test_ids(&plan), ["t"], "{plan:?}");
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["pm"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert_eq!(test_ids(&plan), ["pt"], "{plan:?}");
        assert_eq!(plan.suggested_filters["pytest"], ["-k", "test_area"]);
    }

    #[test]
    fn pub_items_of_a_library_in_a_multi_crate_workspace_force_fallback() {
        let mut private = sym("h", "ca", "rust", "function", "h", "fn h() {}", &[]);
        private.visibility = "private".into();
        let ws = snapshot(
            &[
                ("ca", "rust", "crates/a/src/lib.rs"),
                ("cat", "rust", "crates/a/tests/t.rs"),
                ("cb", "rust", "crates/b/src/lib.rs"),
            ],
            vec![
                sym("f", "ca", "rust", "function", "f", "pub fn f() {}", &[]),
                private,
                sym(
                    "t",
                    "cat",
                    "rust",
                    "function",
                    "t",
                    "#[test]\nfn t() {}",
                    &["f", "h"],
                ),
                sym("g", "cb", "rust", "function", "g", "pub fn g() {}", &[]),
            ],
        );
        let (store, snap) = store_of(ws);
        // `crates/b` may call `a::f` through an edge the graph never resolved: full run.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["f"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full, "{plan:?}");
        assert!(plan.fallback_reason.unwrap().contains("crates/a/"));
        // A crate-private edit (visited: `h` and the integration test `t`) stays narrowed.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["h"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["t"]);
    }

    /// A resolved two-crate workspace: `crates/b` depends on `crates/a` (its root's `dep_order`
    /// names `a`'s root, as the Rust adapter records it), `b::g` calls `a::f`, and `b`'s
    /// integration test `t` calls `g`. `edit` adjusts symbols and containers before hashing.
    fn resolved_workspace(edit: impl FnOnce(&mut Vec<SymbolVersion>, &mut Snapshot)) -> Snapshot {
        let mut syms = vec![
            sym("f", "ca", "rust", "function", "f", "pub fn f() {}", &[]),
            sym("f2", "cai", "rust", "function", "f2", "pub fn f2() {}", &[]),
            sym(
                "g",
                "cb",
                "rust",
                "function",
                "g",
                "pub fn g() { a::f() }",
                &["f"],
            ),
            sym(
                "t",
                "cbt",
                "rust",
                "function",
                "t",
                "#[test]\nfn t() { b::g() }",
                &["g"],
            ),
        ];
        let mut probe = Snapshot::default();
        edit(&mut syms, &mut probe);
        let mut snap = snapshot(
            &[
                ("ca", "rust", "crates/a/src/lib.rs"),
                ("cai", "rust", "crates/a/src/inner.rs"),
                ("cb", "rust", "crates/b/src/lib.rs"),
                ("cbt", "rust", "crates/b/tests/t.rs"),
            ],
            syms,
        );
        let cb = snap.containers.get_mut("cb").unwrap();
        cb.dep_order = vec![sace_model::DepOrderEntry {
            container_id: "ca".into(),
            side_effect_only: true,
        }];
        for (cid, c) in probe.containers {
            let target = snap.containers.get_mut(&cid).unwrap();
            target.dep_order.extend(c.dep_order);
            target.external_imports.extend(c.external_imports);
        }
        for c in snap.containers.values_mut() {
            c.rehash();
        }
        snap.compute_id();
        snap
    }

    fn plan_for(snap: Snapshot, seeds: &[&str]) -> ImpactTestPlan {
        let (store, snap_id) = store_of(snap);
        find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap_id,
            &ids(seeds),
            &BTreeSet::new(),
        )
        .unwrap()
    }

    fn with_imports(snap: &mut Snapshot, cid: &str, imports: &[&str], deps: &[&str]) {
        let mut c = Container::new(cid, "rust", "module", "", false);
        c.external_imports = imports.iter().map(|i| (*i).to_string()).collect();
        c.dep_order = deps
            .iter()
            .map(|d| sace_model::DepOrderEntry {
                container_id: (*d).to_string(),
                side_effect_only: false,
            })
            .collect();
        snap.containers.insert(cid.to_string(), c);
    }

    #[test]
    fn resolved_cross_crate_callers_narrow_to_the_dependent_crate() {
        let plan = plan_for(resolved_workspace(|_, _| {}), &["f"]);
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["t"]);
        assert_eq!(plan.suggested_filters["cargo"], ["--", "t"]);
        // A resolved `use a::inner::f2;` (its home container is in `b`'s `dep_order`).
        let snap = resolved_workspace(|syms, snap| {
            syms.push(sym(
                "h",
                "cb",
                "rust",
                "function",
                "h",
                "pub fn h() { f2() }",
                &["f2"],
            ));
            syms.push(sym(
                "t2",
                "cbt",
                "rust",
                "function",
                "t2",
                "#[test]\nfn t2() { b::h() }",
                &["h"],
            ));
            with_imports(snap, "cb", &["use a::inner::f2;"], &["cai"]);
        });
        let plan = plan_for(snap, &["f2"]);
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["t2"]);
        // `a::inner::f` names the visited `f` only by its last segment: it resolved to `inner`'s
        // own `f`, so it hides no caller.
        let snap = resolved_workspace(|syms, _| {
            syms.push(sym(
                "f_inner",
                "cai",
                "rust",
                "function",
                "f",
                "pub fn f() {}",
                &[],
            ));
            syms.push(sym(
                "h",
                "cb",
                "rust",
                "function",
                "h",
                "pub fn h() { a::inner::f() }",
                &["f_inner"],
            ));
        });
        let plan = plan_for(snap, &["f"]);
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["t"]);
    }

    #[test]
    fn a_library_nobody_depends_on_needs_no_cross_crate_fallback() {
        let snap = resolved_workspace(|syms, snap| {
            syms.retain(|s| s.symbol_id != "g" && s.symbol_id != "t");
            syms.push(sym(
                "ta",
                "cat",
                "rust",
                "function",
                "ta",
                "#[test]\nfn ta() { a::f() }",
                &["f"],
            ));
            // `b` now depends on `c`, not on `a`: the graph still holds resolved crate edges.
            with_imports(snap, "cb", &[], &[]);
        });
        let mut snap = snap;
        let mut cat = Container::new("cat", "rust", "module", "crates/a/tests/at.rs", false);
        cat.members = vec!["ta".into()];
        cat.rehash();
        snap.containers.insert("cat".into(), cat);
        let mut cc = Container::new("cc", "rust", "crate_root", "crates/c/src/lib.rs", false);
        cc.rehash();
        snap.containers.insert("cc".into(), cc);
        let cb = snap.containers.get_mut("cb").unwrap();
        cb.dep_order = vec![sace_model::DepOrderEntry {
            container_id: "cc".into(),
            side_effect_only: true,
        }];
        cb.rehash();
        snap.compute_id();
        let plan = plan_for(snap, &["f"]);
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["ta"]);
    }

    /// Hostile cross-crate cases the graph cannot vouch for: each must fall back with a reason.
    #[test]
    fn hidden_cross_crate_callers_force_fallback() {
        type Edit = fn(&mut Vec<SymbolVersion>, &mut Snapshot);
        let cases: [(&str, &[&str], Edit, &str); 7] = [
            (
                "file glob",
                &["f"],
                |_, snap| with_imports(snap, "cb", &["use a::*;"], &["ca"]),
                "glob-imports `a::…::*`",
            ),
            (
                "body glob",
                &["f"],
                |syms, _| {
                    syms.push(sym(
                        "h",
                        "cb",
                        "rust",
                        "function",
                        "h",
                        "fn h() { use a::prelude::*; }",
                        &[],
                    ));
                },
                "glob-imports `a::…::*`",
            ),
            (
                "trait",
                &["f", "tr"],
                |syms, _| {
                    syms.push(sym(
                        "tr",
                        "ca",
                        "rust",
                        "trait",
                        "Tr",
                        "pub trait Tr { fn m(&self); }",
                        &[],
                    ));
                },
                "is a trait",
            ),
            (
                "macro",
                &["f"],
                |syms, _| {
                    let mut mac = sym(
                        "mac",
                        "ca",
                        "rust",
                        "macro",
                        "mac",
                        "#[macro_export]\nmacro_rules! mac { () => { $crate::f() } }",
                        &["f"],
                    );
                    mac.refs = [DependencyEdge {
                        to: "f".into(),
                        kind: EdgeKind::References,
                    }]
                    .into();
                    syms.push(mac);
                },
                "is a macro",
            ),
            (
                "method call",
                &["f"],
                |syms, _| {
                    let mut imp = sym("imp", "ca", "rust", "impl", "impl_S", "impl S {}", &[]);
                    imp.visibility = "private".into();
                    let mut bump = sym(
                        "bump",
                        "ca",
                        "rust",
                        "function",
                        "bump",
                        "pub fn bump(&self) { f() }",
                        &["f"],
                    );
                    bump.parent_id = Some("imp".into());
                    syms.push(imp);
                    syms.push(bump);
                    syms.push(sym(
                        "h",
                        "cb",
                        "rust",
                        "function",
                        "h",
                        "pub fn h(s: &dyn std::any::Any) { s.bump() }",
                        &[],
                    ));
                },
                "calls a method `bump`",
            ),
            (
                "unresolved path",
                &["f"],
                |syms, _| {
                    syms.push(sym(
                        "h",
                        "cb",
                        "rust",
                        "function",
                        "h",
                        "pub fn h() { a::generated::f() }",
                        &[],
                    ));
                },
                "names `a::…::f`",
            ),
            (
                "unresolved import",
                &["f2"],
                |_, snap| with_imports(snap, "cb", &["use a::inner::f2 as two;"], &["ca"]),
                "imports `a::…::f2`",
            ),
        ];
        for (name, seeds, edit, fragment) in cases {
            let plan = plan_for(resolved_workspace(edit), seeds);
            assert!(plan.fallback_to_full, "{name}: {plan:?}");
            let reason = plan.fallback_reason.unwrap_or_default();
            assert!(reason.contains(fragment), "{name}: {reason}");
        }
    }

    #[test]
    fn bfs_cap_forces_fallback() {
        // MAX_IMPACT_VISITED + 1 direct callers of `s0`: the second BFS layer trips the cap.
        let mut syms = vec![
            sym("s0", "c", "rust", "function", "s0", "fn s0() {}", &[]),
            sym(
                "t",
                "ct",
                "rust",
                "function",
                "t",
                "#[test]\nfn t() {}",
                &["s0"],
            ),
        ];
        for i in 0..=MAX_IMPACT_VISITED {
            let id = format!("f{i}");
            syms.push(sym(&id, "c", "rust", "function", &id, "fn f() {}", &["s0"]));
        }
        let fx = snapshot(
            &[("c", "rust", "src/lib.rs"), ("ct", "rust", "tests/t.rs")],
            syms,
        );
        let (store, snap) = store_of(fx);
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["s0"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full);
        assert!(plan.fallback_reason.unwrap().contains("safety cap"));
        assert!(plan.visited_symbols > MAX_IMPACT_VISITED);
    }

    /// A PHP method shaped like the PHP adapter's output (`Class::method`, indented body).
    fn php_method(id: &str, ctr: &str, name: &str, body: &str, calls: &[&str]) -> SymbolVersion {
        sym(id, ctr, "php", "method", name, body, calls)
    }

    #[test]
    fn phpunit_standard_attribute_and_helper_methods() {
        let path = "tests/Feature/ImportCatalogRecordsFromCsvTest.php";
        // Standard `test_*` / `testFoo` methods without `@test` / `#[Test]`, under
        // the adapter's qualified `Class::method` names.
        let snake = php_method(
            "s",
            "c",
            "ImportCatalogRecordsFromCsvTest::test_happy_path_imports_records",
            "    public function test_happy_path_imports_records(): void\n    {\n        $this->assertTrue(true);\n    }",
            &[],
        );
        assert_eq!(
            classify_test(&snake, path),
            Some((
                "phpunit",
                vec![
                    "ImportCatalogRecordsFromCsvTest::test_happy_path_imports_records".to_string()
                ]
            ))
        );
        let camel = php_method(
            "cc",
            "c",
            "ImportCatalogRecordsFromCsvTest::testCreatesRecord",
            "    public function testCreatesRecord(): void\n    {\n    }",
            &[],
        );
        assert_eq!(classify_test(&camel, path).map(|t| t.0), Some("phpunit"));
        assert_eq!(classify_test(&camel, "app/Actions/Import.php"), None);
        // `*Test.php` outside `tests/`, implicitly public.
        let implicit = php_method(
            "i",
            "c",
            "RecordTest::testDefaults",
            "    function testDefaults() {}",
            &[],
        );
        assert_eq!(
            classify_test(&implicit, "app/RecordTest.php").map(|t| t.0),
            Some("phpunit")
        );
        // A `static fn` closure inside a real test does not make the test static.
        let closure = php_method(
            "cl",
            "c",
            "ImportCatalogRecordsFromCsvTest::test_maps_rows",
            "    public function test_maps_rows(): void\n    {\n        $f = static function ($r) { return $r; };\n    }",
            &[],
        );
        assert_eq!(classify_test(&closure, path).map(|t| t.0), Some("phpunit"));

        // `@test` (doc or body docblock) and `#[Test]` (bare, qualified, grouped) still select.
        let mut doc_tag = php_method(
            "d",
            "c",
            "ImportCatalogRecordsFromCsvTest::imports_rows",
            "    public function imports_rows(): void {}",
            &[],
        );
        doc_tag.doc = "/**\n * @test\n */".into();
        assert_eq!(classify_test(&doc_tag, path).map(|t| t.0), Some("phpunit"));
        for (name, body) in [
            (
                "ImportCatalogRecordsFromCsvTest::skips_blank_rows",
                "    /** @test */\n    public function skips_blank_rows(): void {}",
            ),
            (
                "ImportCatalogRecordsFromCsvTest::rejects_bad_headers",
                "    #[Test]\n    public function rejects_bad_headers(): void {}",
            ),
            (
                "ImportCatalogRecordsFromCsvTest::rejects_empty_file",
                "    #[\\PHPUnit\\Framework\\Attributes\\Test, Group('csv')]\n    public function rejects_empty_file(): void {}",
            ),
        ] {
            let marked = php_method("m", "c", name, body, &[]);
            assert_eq!(
                classify_test(&marked, path),
                Some(("phpunit", vec![name.to_string()])),
                "{name}"
            );
        }

        // Helpers in a `*Test.php` file are never runnable tests.
        for (name, body) in [
            (
                "ImportCatalogRecordsFromCsvTest::makeCsv",
                "    private function makeCsv(array $rows): string\n    {\n        return '';\n    }",
            ),
            (
                "ImportCatalogRecordsFromCsvTest::testRows",
                "    private function testRows(): array { return []; }",
            ),
            (
                "ImportCatalogRecordsFromCsvTest::test_fixture",
                "    protected function test_fixture(): void {}",
            ),
            (
                "ImportCatalogRecordsFromCsvTest::testDataProvider",
                "    public static function testDataProvider(): array { return []; }",
            ),
            (
                "ImportCatalogRecordsFromCsvTest::describe",
                "    /** @testdox describes */\n    public function describe(): string { return ''; }",
            ),
        ] {
            let helper = php_method("h", "c", name, body, &[]);
            assert_eq!(classify_test(&helper, path), None, "{name}");
        }
    }

    #[test]
    fn phpunit_seeds_select_their_tests_or_fail_safe() {
        let t = "ImportCatalogRecordsFromCsvTest";
        let fx = snapshot(
            &[
                (
                    "c_app",
                    "php",
                    "app/Actions/ImportCatalogRecordsFromCsv.php",
                ),
                (
                    "c_t",
                    "php",
                    "tests/Feature/ImportCatalogRecordsFromCsvTest.php",
                ),
            ],
            vec![
                php_method(
                    "handle",
                    "c_app",
                    "ImportCatalogRecordsFromCsv::handle",
                    "    public function handle(string $csv): int\n    {\n        return 0;\n    }",
                    &[],
                ),
                php_method(
                    "happy",
                    "c_t",
                    &format!("{t}::test_happy_path_imports_records"),
                    "    public function test_happy_path_imports_records(): void\n    {\n        (new ImportCatalogRecordsFromCsv())->handle($this->makeCsv([]));\n    }",
                    &["handle", "make_csv"],
                ),
                php_method(
                    "creates",
                    "c_t",
                    &format!("{t}::testCreatesRecord"),
                    "    public function testCreatesRecord(): void\n    {\n        (new ImportCatalogRecordsFromCsv())->handle('');\n    }",
                    &["handle"],
                ),
                php_method(
                    "make_csv",
                    "c_t",
                    &format!("{t}::makeCsv"),
                    "    private function makeCsv(array $rows): string\n    {\n        return '';\n    }",
                    &[],
                ),
                php_method(
                    "unused",
                    "c_t",
                    &format!("{t}::unusedHelper"),
                    "    private function unusedHelper(): void {}",
                    &[],
                ),
            ],
        );
        let (store, snap) = store_of(fx);
        // Direct test-method seed: the test method itself is selected (depth 0), not an empty plan.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["happy"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["happy"]);
        assert_eq!(plan.tests[0].depth, 0);
        assert_eq!(
            plan.suggested_filters["phpunit"],
            [
                "--filter",
                "ImportCatalogRecordsFromCsvTest::test_happy_path_imports_records"
            ]
        );
        // A production edit selects both standard-named callers.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["handle"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["creates", "happy"]);
        assert_eq!(plan.tests[0].depth, 1);
        // A helper with a test caller selects that caller, never the helper itself.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["make_csv"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["happy"]);
        // A helper nobody calls: 0 tests from a test-file seed fails safe.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["unused"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(plan.fallback_to_full, "{plan:?}");
        assert!(plan.tests.is_empty());
        assert!(plan.fallback_reason.unwrap().contains("test file"));
        // The whole test container: its runnable tests only.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &BTreeSet::new(),
            &ids(&["c_t"]),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["creates", "happy"]);
    }

    #[test]
    fn seeds_in_test_files_never_yield_an_empty_narrowed_plan() {
        let fx = snapshot(
            &[
                ("c", "rust", "src/lib.rs"),
                ("c_t", "rust", "tests/it.rs"),
                ("c_js", "typescript", "web/add.test.ts"),
                ("c_py", "python", "pkg/test_io.py"),
                ("c_base", "php", "tests/TestCase.php"),
            ],
            vec![
                sym("f", "c", "rust", "function", "f", "pub fn f() {}", &[]),
                sym(
                    "t",
                    "c_t",
                    "rust",
                    "function",
                    "t",
                    "#[test]\nfn t() {}",
                    &["f"],
                ),
                sym(
                    "fixture",
                    "c_t",
                    "rust",
                    "function",
                    "fixture",
                    "fn fixture() {}",
                    &[],
                ),
                sym(
                    "render",
                    "c_js",
                    "typescript",
                    "function",
                    "render",
                    "function render() {}",
                    &[],
                ),
                sym(
                    "make_io",
                    "c_py",
                    "python",
                    "function",
                    "make_io",
                    "def make_io(): pass",
                    &[],
                ),
                sym(
                    "base",
                    "c_base",
                    "php",
                    "class",
                    "TestCase",
                    "abstract class TestCase extends BaseTestCase {}",
                    &[],
                ),
            ],
        );
        let (store, snap) = store_of(fx);
        for seed in ["fixture", "render", "make_io", "base"] {
            let plan = find_impacted_tests(
                &store,
                &SidecarConventions,
                &snap,
                &ids(&[seed]),
                &BTreeSet::new(),
            )
            .unwrap();
            assert!(plan.fallback_to_full, "{seed}: {plan:?}");
            assert!(plan.tests.is_empty(), "{seed}: {plan:?}");
            assert!(
                plan.fallback_reason
                    .as_deref()
                    .is_some_and(|r| r.contains("test file")),
                "{seed}: {plan:?}"
            );
        }
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &BTreeSet::new(),
            &ids(&["c_base"]),
        )
        .unwrap();
        assert!(plan.fallback_to_full, "{plan:?}");
        // A seed whose test-file caller IS a test stays narrowed.
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap,
            &ids(&["f"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        assert_eq!(test_ids(&plan), ["t"]);
        for (path, test) in [
            ("tests/Feature/UserTest.php", true),
            ("app/UserTest.php", true),
            ("crates/x/src/io_test.rs", true),
            ("crates/x/src/tests.rs", true),
            ("web/src/add.test.ts", true),
            ("web/src/add.spec.ts", true),
            ("web/src/__tests__/add.ts", true),
            ("pkg/test_io.py", true),
            ("pkg/io_test.py", true),
            ("crates/x/tests/it.rs", true),
            ("src/lib.rs", false),
            ("app/Models/Testimonial.php", false),
            ("pkg/testing.py", false),
            ("src/latest.rs", false),
        ] {
            assert_eq!(is_test_path(path), test, "{path}");
        }
    }
}

#[cfg(test)]
mod fallback_path_tests {
    use super::is_fallback_path;

    #[test]
    fn lockfiles_toolchain_and_discovery_settings_force_a_full_run() {
        for path in [
            "pnpm-lock.yaml",
            "web/yarn.lock",
            "bun.lock",
            "api/uv.lock",
            "poetry.lock",
            "requirements-dev.txt",
            "pnpm-workspace.yaml",
            "tsconfig.base.json",
            "babel.config.cjs",
            ".babelrc.json",
            "turbo.json",
            "deno.json",
            "jest.setup.ts",
            "playwright.config.ts",
            ".cargo/config.toml",
            "rust-toolchain",
            "backend/.env.test",
            "backend/settings.py",
        ] {
            assert!(is_fallback_path(path), "{path}");
        }
    }

    #[test]
    fn vitest_nx_gradle_and_xcode_configs_force_a_full_run() {
        for p in [
            "vite.config.ts",
            "packages/a/vitest.workspace.ts",
            "web/vitest.setup.ts",
            "nx.json",
            "libs/ui/project.json",
            "app/build.gradle.kts",
            "settings.gradle",
            "gradle.properties",
            "Package.swift",
            "App.xcodeproj/project.pbxproj",
        ] {
            assert!(is_fallback_path(p), "{p}");
        }
        assert!(!is_fallback_path("libs/ui/src/button.test.ts"));
        assert!(!is_fallback_path("app/src/test/java/com/acme/FooTest.java"));
    }
}

#[cfg(test)]
mod go_test_classification_tests {
    use super::{classify_test, is_fallback_path, is_test_path, runner_filter_args};
    use sace_model::{Contract, SymbolVersion};
    use std::collections::BTreeSet;

    fn go_fn(kind: &str, name: &str, body: &str) -> SymbolVersion {
        SymbolVersion {
            symbol_id: format!("sym_{name}"),
            alive: true,
            language: "go".into(),
            kind: kind.into(),
            display_name: name.into(),
            namespace: "value".into(),
            container_id: "ctr_go".into(),
            parent_id: None,
            visibility: "pub".into(),
            body: body.into(),
            doc: String::new(),
            contract: Contract::new("go", name),
            refs: BTreeSet::new(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: format!("v_{name}"),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        }
    }

    fn go_names(sv: &SymbolVersion, path: &str) -> Option<(&'static str, Vec<String>)> {
        classify_test(sv, path)
    }

    #[test]
    fn go_test_benchmark_fuzz_and_example_functions_in_test_files_are_tests() {
        for (name, body) in [
            ("TestAdd", "func TestAdd(t *testing.T) {\n\tt.Log(1)\n}"),
            ("Test_sub", "func Test_sub(t *testing.T) {}"),
            ("Test", "func Test(t *testing.T) {}"),
            ("BenchmarkAdd", "func BenchmarkAdd(b *testing.B) {}"),
            ("FuzzParse", "func FuzzParse(f *testing.F) {}"),
            ("ExampleAdd", "// Output: 3\nfunc ExampleAdd() {}"),
        ] {
            let sv = go_fn("function", name, body);
            assert_eq!(
                go_names(&sv, "pkg/math/add_test.go"),
                Some(("go", vec![name.to_string()])),
                "{name}"
            );
        }
        let qualified = go_fn("function", "math.TestMul", "func TestMul(t *testing.T) {}");
        assert_eq!(
            go_names(&qualified, "math_test.go"),
            Some(("go", vec!["TestMul".to_string()]))
        );
    }

    #[test]
    fn go_non_tests_are_not_classified() {
        // Lowercase continuation: `Testify` / `Benchmarking` are ordinary helpers.
        let helper = go_fn("function", "Testify", "func Testify(t *testing.T) {}");
        assert_eq!(go_names(&helper, "a_test.go"), None);
        let helper = go_fn("function", "setupDB", "func setupDB(t *testing.T) {}");
        assert_eq!(go_names(&helper, "a_test.go"), None);
        // Not a `*_test.go` file.
        let prod = go_fn("function", "TestAdd", "func TestAdd(t *testing.T) {}");
        assert_eq!(go_names(&prod, "pkg/math/add.go"), None);
        // Testify suite methods are not top-level `-run` names.
        let method = go_fn("method", "TestCreate", "func (s *Suite) TestCreate() {}");
        assert_eq!(go_names(&method, "suite_test.go"), None);
        let receiver = go_fn("function", "TestCreate", "func (s *Suite) TestCreate() {}");
        assert_eq!(go_names(&receiver, "suite_test.go"), None);
        // A body that merely mentions the name does not declare it.
        let mention = go_fn("var", "TestTable", "var TestTable = []int{1}");
        assert_eq!(go_names(&mention, "a_test.go"), None);
    }

    #[test]
    fn go_filters_are_one_anchored_run_alternation() {
        let names: BTreeSet<String> = ["TestB", "TestA", "FuzzC"]
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(
            runner_filter_args("go", &names),
            ["-run", "^(FuzzC|TestA|TestB)$"]
        );
        let one: BTreeSet<String> = std::iter::once("TestOnly".to_string()).collect();
        assert_eq!(runner_filter_args("go", &one), ["-run", "^(TestOnly)$"]);
    }

    #[test]
    fn go_manifests_force_a_full_run_and_test_files_are_test_paths() {
        for p in ["go.mod", "svc/go.sum", "go.work", "go.work.sum"] {
            assert!(is_fallback_path(p), "{p}");
        }
        assert!(!is_fallback_path("pkg/math/add_test.go"));
        assert!(is_test_path("pkg/math/add_test.go"));
        assert!(!is_test_path("pkg/math/add.go"));
    }
}

#[cfg(test)]
mod quint_test_classification_tests {
    use super::*;
    use sace_engine::MemoryStore;
    use sace_model::{Container, Contract, DependencyEdge, EdgeKind, Snapshot};

    fn quint_sym(id: &str, ctr: &str, kind: &str, name: &str, calls: &[&str]) -> SymbolVersion {
        SymbolVersion {
            symbol_id: id.into(),
            alive: true,
            language: "quint".into(),
            kind: kind.into(),
            display_name: name.into(),
            namespace: "value".into(),
            container_id: ctr.into(),
            parent_id: None,
            visibility: "pub".into(),
            body: format!("{kind} {name} = true"),
            doc: String::new(),
            contract: Contract::new("quint", name),
            refs: calls
                .iter()
                .map(|t| DependencyEdge {
                    to: (*t).to_string(),
                    kind: EdgeKind::Calls,
                })
                .collect(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: format!("v_{id}"),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        }
    }

    fn names(items: &[&str]) -> BTreeSet<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    fn impacted(id: &str, runner: &str, path: &str, filter: &str) -> ImpactedTest {
        ImpactedTest {
            symbol_id: id.into(),
            name: filter.into(),
            kind: "run".into(),
            language: "quint".into(),
            container_id: format!("ctr_{id}"),
            path: path.into(),
            runner: runner.into(),
            filters: vec![filter.into()],
            depth: 1,
        }
    }

    #[test]
    fn quint_run_definitions_are_tests_and_other_declarations_are_not() {
        let run = quint_sym("r", "c", "run", "commitTest", &[]);
        assert_eq!(
            classify_test(&run, "models/commit.qnt"),
            Some(("quint", vec!["commitTest".to_string()]))
        );
        // The `.qnt` extension alone selects the Quint rules.
        let mut by_ext = run.clone();
        by_ext.language = "config".into();
        assert_eq!(
            classify_test(&by_ext, "models/commit.qnt").map(|(r, _)| r),
            Some("quint")
        );
        for kind in [
            "val", "def", "pure def", "action", "temporal", "var", "module",
        ] {
            let decl = quint_sym("d", "c", kind, "commitTest", &[]);
            assert_eq!(classify_test(&decl, "models/commit.qnt"), None, "{kind}");
        }
        let mut dead = run.clone();
        dead.alive = false;
        assert_eq!(classify_test(&dead, "models/commit.qnt"), None);
        // A module-qualified display name keeps the run's own name.
        let qualified = quint_sym("q", "c", "run", "commit::replayTest", &[]);
        assert_eq!(
            classify_test(&qualified, "models/commit.qnt"),
            Some(("quint", vec!["replayTest".to_string()]))
        );
        // A name that is not a plain identifier yields no filter (the plan then fails open).
        let odd = quint_sym("o", "c", "run", "bad name", &[]);
        assert_eq!(
            classify_test(&odd, "models/commit.qnt"),
            Some(("quint", Vec::new()))
        );
    }

    #[test]
    fn quint_match_filters_are_anchored_and_split_per_module() {
        assert_eq!(
            runner_filter_args("quint", &names(&["bTest", "aTest"])),
            ["--match", "^(aTest|bTest)$"]
        );
        let tests = [
            impacted("a", "quint", "models/commit.qnt", "aTest"),
            impacted("b", "quint", "models/commit.qnt", "bTest"),
            impacted("g", "quint", "models/gc.qnt", "gcTest"),
            impacted("r", "cargo", "src/lib.rs", "rust_test"),
        ];
        let per_file = quint_file_filters(&tests);
        assert_eq!(per_file.len(), 2, "{per_file:?}");
        assert_eq!(
            per_file["quint:models/commit.qnt"],
            ["test", "models/commit.qnt", "--match", "^(aTest|bTest)$"]
        );
        assert_eq!(
            per_file["quint:models/gc.qnt"],
            ["test", "models/gc.qnt", "--match", "^(gcTest)$"]
        );
        // A run whose filter cannot be derived never yields an invocation selecting nothing.
        let mut empty = impacted("e", "quint", "models/x.qnt", "eTest");
        empty.filters.clear();
        assert!(quint_file_filters(&[empty]).is_empty());
    }

    #[test]
    fn impact_plan_selects_reachable_quint_runs_with_quint_test_invocations() {
        let syms = vec![
            quint_sym("step", "c", "action", "step", &[]),
            quint_sym("step_t", "c", "run", "stepTest", &["step"]),
            quint_sym("other_t", "c", "run", "otherTest", &["init"]),
            quint_sym("init", "c", "action", "init", &[]),
            quint_sym("gc_t", "c_gc", "run", "gcTest", &["step"]),
        ];
        let mut snap = Snapshot::default();
        for (cid, path) in [("c", "models/commit.qnt"), ("c_gc", "models/gc.qnt")] {
            let mut c = Container::new(cid, "quint", "module", path, false);
            c.members = syms
                .iter()
                .filter(|s| s.container_id == cid)
                .map(|s| s.symbol_id.clone())
                .collect();
            c.rehash();
            snap.containers.insert(cid.to_string(), c);
        }
        for s in syms {
            snap.symbols.insert(s.symbol_id.clone(), s);
        }
        snap.compute_id();
        let snap_id = snap.snapshot_id.clone();
        let store = MemoryStore::init_with_root(snap, "main").0;
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap_id,
            &names(&["step"]),
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        let selected: Vec<(&str, &str)> = plan
            .tests
            .iter()
            .map(|t| (t.symbol_id.as_str(), t.runner.as_str()))
            .collect();
        assert_eq!(selected, [("step_t", "quint"), ("gc_t", "quint")]);
        assert_eq!(
            plan.suggested_filters["quint"],
            ["--match", "^(gcTest|stepTest)$"]
        );
        assert_eq!(
            plan.suggested_filters["quint:models/commit.qnt"],
            ["test", "models/commit.qnt", "--match", "^(stepTest)$"]
        );
        assert_eq!(
            plan.suggested_filters["quint:models/gc.qnt"],
            ["test", "models/gc.qnt", "--match", "^(gcTest)$"]
        );
    }
}

#[cfg(test)]
mod swift_test_classification_tests {
    use super::{
        SidecarConventions, classify_test, find_impacted_tests, is_fallback_path, is_test_path,
    };
    use super::{runner_filter_args, swift_filter_regex};
    use sace_engine::MemoryStore;
    use sace_model::{Container, Contract, DependencyEdge, EdgeKind, Snapshot, SymbolVersion};
    use std::collections::BTreeSet;

    const TESTS: &str = "Tests/CoreTests/ParserTests.swift";

    fn swift(id: &str, kind: &str, name: &str, body: &str, calls: &[&str]) -> SymbolVersion {
        let ctr = if id.starts_with("t_") {
            "c_test"
        } else {
            "c_src"
        };
        SymbolVersion {
            symbol_id: id.into(),
            alive: true,
            language: "swift".into(),
            kind: kind.into(),
            display_name: name.into(),
            namespace: "value".into(),
            container_id: ctr.into(),
            parent_id: None,
            visibility: "internal".into(),
            body: body.into(),
            doc: String::new(),
            contract: Contract::new("swift", name),
            refs: calls
                .iter()
                .map(|t| DependencyEdge {
                    to: (*t).to_string(),
                    kind: EdgeKind::Calls,
                })
                .collect(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: format!("v_{id}"),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        }
    }

    /// The `swift` filter names of `(kind, name, body)` in the file at `path`.
    fn names(kind: &str, name: &str, body: &str, path: &str) -> Option<Vec<String>> {
        classify_test(&swift("x", kind, name, body, &[]), path).map(|(runner, n)| {
            assert_eq!(runner, "swift");
            n
        })
    }

    #[expect(
        clippy::unnecessary_wraps,
        reason = "compared against `names`, which returns an `Option`"
    )]
    fn one(name: &str) -> Option<Vec<String>> {
        Some(vec![name.to_string()])
    }

    #[test]
    fn swift_testing_test_functions_are_tests_anywhere() {
        let body = "@Test func parsesEmpty() async throws {\n    #expect(parse(\"\") == nil)\n}";
        assert_eq!(
            names("function", "parsesEmpty()", body, TESTS),
            one("parsesEmpty")
        );
        assert_eq!(
            names("function", "parsesEmpty", body, "Sources/Core/Inline.swift"),
            one("parsesEmpty")
        );
        let member = "@Test(\"rejects garbage\", arguments: [\"x\", \"y\"])\n\
                      func rejectsGarbage(input: String) {\n    #expect(parse(input) == nil)\n}";
        assert_eq!(
            names("method", "ParserSuite::rejectsGarbage", member, TESTS),
            one("ParserSuite.rejectsGarbage")
        );
        // `@TestFixture` is not `@Test`.
        let fixture = "@TestFixture func makeFixture() {}";
        assert_eq!(names("function", "makeFixture", fixture, TESTS), None);
    }

    #[test]
    fn xctest_methods_need_a_test_file_a_test_name_and_no_parameters() {
        let body = "func testParse() throws {\n    XCTAssertEqual(parse(\"1\"), 1)\n}";
        let name = "ParserTests.testParse";
        assert_eq!(names("method", name, body, TESTS), one(name));
        assert_eq!(
            names("method", name, body, "Tests/ParserTests/Parser.swift"),
            one(name)
        );
        // Production code never holds XCTest methods.
        assert_eq!(
            names("method", name, body, "Sources/Core/Parser.swift"),
            None
        );
        for (short, body) in [
            ("testWith", "func testWith(value: Int) {}"),
            ("testParse", "static func testParse() {}"),
            ("testParse", "class func testParse() {}"),
            ("testParse", "private func testParse() {}"),
            ("testParse", "fileprivate func testParse() {}"),
            ("makeParser", "func makeParser() {}"),
        ] {
            let name = format!("ParserTests.{short}");
            assert_eq!(names("method", &name, body, TESTS), None, "{body}");
        }
        // No parsable declaration: trust the `test*` name (a filter matching nothing is harmless).
        assert_eq!(
            names("method", "testLegacy()", "", TESTS),
            one("testLegacy")
        );
    }

    #[test]
    fn test_bearing_types_select_their_whole_suite() {
        let case = "final class ParserTests: XCTestCase {\n    func helper() {}\n}";
        assert_eq!(
            names("class", "ParserTests", case, "Sources/Odd.swift"),
            one("ParserTests")
        );
        let suite = "@Suite(\"Math\") struct MathSuite {\n    func helper() {}\n}";
        assert_eq!(names("struct", "MathSuite", suite, TESTS), one("MathSuite"));
        let holder = "struct Checks {\n    @Test func adds() {}\n}";
        assert_eq!(names("struct", "Checks", holder, TESTS), one("Checks"));
        let ext = "extension ParserTests {\n    func testExtra() {}\n}";
        assert_eq!(
            names("extension", "ParserTests", ext, TESTS),
            one("ParserTests")
        );
        // `XCTestCaseHelpers` is not `XCTestCase`; a plain model type is no test.
        let lookalike = "class Helper: XCTestCaseHelpers {}";
        assert_eq!(
            names("class", "Helper", lookalike, "Sources/Helper.swift"),
            None
        );
        assert_eq!(
            names("struct", "Point", "struct Point { var x: Int }", TESTS),
            None
        );
    }

    #[test]
    fn swift_filters_match_xctest_and_swift_testing_specifiers() {
        assert_eq!(
            swift_filter_regex("ParserTests.testParse"),
            "ParserTests[./]testParse"
        );
        assert_eq!(
            swift_filter_regex("Outer.Inner.check"),
            "Outer[./]Inner[./]check"
        );
        assert_eq!(swift_filter_regex("parsesEmpty"), "parsesEmpty");
        let names: BTreeSet<String> = ["ParserTests.testParse", "parsesEmpty", "MathSuite"]
            .iter()
            .map(ToString::to_string)
            .collect();
        assert_eq!(
            runner_filter_args("swift", &names),
            ["--filter", "MathSuite|ParserTests[./]testParse|parsesEmpty"]
        );
    }

    #[test]
    fn swift_test_paths_and_manifests() {
        for (path, test) in [
            (TESTS, true),
            ("Tests/CoreTests/Fixtures.swift", true),
            ("App/AppTests/LoginTests.swift", true),
            ("App/UITests/Flow.swift", true),
            ("Sources/Core/ParserTest.swift", true),
            ("Sources/Core/Parser.swift", false),
            ("Sources/Core/Contest.swift", false),
            ("Sources/Testing/Parser.swift", false),
        ] {
            assert_eq!(is_test_path(path), test, "{path}");
        }
        assert!(is_fallback_path("Package.swift"));
        assert!(!is_fallback_path(TESTS));
    }

    #[test]
    fn impact_plan_selects_only_reachable_swift_tests_with_a_swift_filter() {
        let syms = vec![
            swift(
                "parse",
                "function",
                "parse",
                "func parse(_ s: String) -> Int? { Int(s) }",
                &[],
            ),
            swift(
                "format",
                "function",
                "format",
                "func format(_ i: Int) -> String { \"\" }",
                &[],
            ),
            swift(
                "t_parse",
                "method",
                "ParserTests.testParse",
                "func testParse() {\n    XCTAssertEqual(parse(\"1\"), 1)\n}",
                &["parse"],
            ),
            swift(
                "t_empty",
                "function",
                "parsesEmpty",
                "@Test func parsesEmpty() {\n    #expect(parse(\"\") == nil)\n}",
                &["parse"],
            ),
            swift(
                "t_format",
                "method",
                "ParserTests.testFormat",
                "func testFormat() {\n    XCTAssertEqual(format(1), \"1\")\n}",
                &["format"],
            ),
        ];
        let mut snap = Snapshot::default();
        for (cid, path) in [("c_src", "Sources/Core/Parser.swift"), ("c_test", TESTS)] {
            let mut c = Container::new(cid, "swift", "module", path, false);
            c.members = syms
                .iter()
                .filter(|s| s.container_id == cid)
                .map(|s| s.symbol_id.clone())
                .collect();
            c.rehash();
            snap.containers.insert(cid.to_string(), c);
        }
        for s in syms {
            snap.symbols.insert(s.symbol_id.clone(), s);
        }
        snap.compute_id();
        let snap_id = snap.snapshot_id.clone();
        let store = MemoryStore::init_with_root(snap, "main").0;
        let seeds: BTreeSet<String> = std::iter::once("parse".to_string()).collect();
        let plan = find_impacted_tests(
            &store,
            &SidecarConventions,
            &snap_id,
            &seeds,
            &BTreeSet::new(),
        )
        .unwrap();
        assert!(!plan.fallback_to_full, "{plan:?}");
        let ids: Vec<&str> = plan.tests.iter().map(|t| t.symbol_id.as_str()).collect();
        assert_eq!(ids, ["t_parse", "t_empty"]);
        assert!(
            plan.tests
                .iter()
                .all(|t| t.runner == "swift" && t.depth == 1)
        );
        assert_eq!(
            plan.suggested_filters["swift"],
            ["--filter", "ParserTests[./]testParse|parsesEmpty"]
        );
    }
}
