//! `rename_symbol_body`: token-aware rename of one item name inside a body (or `use` line).
//!
//! Lexes the body with `proc_macro2` (the same tokenizer `syn` uses), so only genuine identifier
//! tokens change: string / char / byte literals, comments, doc comments, lifetimes (`'old`),
//! raw identifiers (`r#old`), field and method names (`x.old`, `x.old()`), struct field names
//! (`S { old: 1 }`), and longer identifiers containing the name are never touched. Identifiers
//! inside macro invocations (`vec![old()]`) are renamed. Every other byte is preserved exactly.

use proc_macro2::{Delimiter, LineColumn, Spacing, TokenStream, TokenTree};
use std::io::Write;
use std::path::Path;
use std::process::Stdio;

/// Rewritten body and number of identifier occurrences replaced.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Renamed {
    pub body: String,
    pub replacements: usize,
}

fn is_valid_ident(name: &str) -> bool {
    syn::parse_str::<syn::Ident>(name).is_ok()
}

/// Byte offset of a `proc_macro2` line/column (1-based line, 0-based char column).
fn byte_offset(line_starts: &[usize], src: &str, lc: LineColumn) -> Option<usize> {
    let line_start = *line_starts.get(lc.line.checked_sub(1)?)?;
    let line = &src[line_start..];
    let col_bytes: usize = line.chars().take(lc.column).map(char::len_utf8).sum();
    Some(line_start + col_bytes)
}

#[derive(Default)]
struct RenameMatches {
    ordinary: Vec<proc_macro2::Span>,
    self_members: Vec<proc_macro2::Span>,
}

fn collect(
    stream: TokenStream,
    in_brace: bool,
    in_method: bool,
    old: &str,
    out: &mut RenameMatches,
) {
    let tokens: Vec<TokenTree> = stream.into_iter().collect();
    for (i, tok) in tokens.iter().enumerate() {
        match tok {
            TokenTree::Group(g) => {
                collect(
                    g.stream(),
                    g.delimiter() == Delimiter::Brace,
                    in_method,
                    old,
                    out,
                );
            }
            TokenTree::Ident(id) if id == old => {
                let prev = i.checked_sub(1).and_then(|j| tokens.get(j));
                let prev2 = i.checked_sub(2).and_then(|j| tokens.get(j));
                let next = tokens.get(i + 1);
                let next2 = tokens.get(i + 2);
                let punct = |t: Option<&TokenTree>, c: char| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c);
                // `'old` lifetime / label.
                let lifetime = matches!(
                    prev,
                    Some(TokenTree::Punct(p)) if p.as_char() == '\'' && p.spacing() == Spacing::Joint
                );
                // `x.old` field / method — but `a..old` (a range) is a value use.
                let member = punct(prev, '.') && !punct(prev2, '.');
                let self_method = in_method
                    && member
                    && matches!(prev2, Some(TokenTree::Ident(receiver)) if receiver == "self")
                    && (matches!(next, Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Parenthesis)
                        || (punct(next, ':')
                            && punct(next2, ':')
                            && punct(tokens.get(i + 3), '<')));
                // `S { old: 1 }` / `struct S { old: T }` field name (not `old::path`).
                // `let old: T` / `let mut old: T` is a binding, renamed with its uses.
                let binding = matches!(
                    prev,
                    Some(TokenTree::Ident(k)) if k == "let" || k == "mut" || k == "ref"
                );
                let field_name = !binding
                    && in_brace
                    && punct(next, ':')
                    && !punct(next2, ':')
                    && !matches!(
                        next,
                        Some(TokenTree::Punct(p)) if p.spacing() == Spacing::Joint
                    );
                let self_qualified = in_method
                    && punct(prev, ':')
                    && punct(prev2, ':')
                    && i.checked_sub(3).and_then(|n| tokens.get(n)).is_some_and(
                        |token| matches!(token, TokenTree::Ident(name) if name == "Self"),
                    );
                if self_method || self_qualified {
                    out.self_members.push(id.span());
                } else if !lifetime && !member && !field_name {
                    out.ordinary.push(id.span());
                }
            }
            _ => {}
        }
    }
}

/// Rewrite identifier tokens, including statically recognizable `self` calls in methods.
pub(crate) fn rename_symbol_body(
    body: &str,
    old: &str,
    new: &str,
    is_definition: bool,
) -> Result<Renamed, String> {
    let old = crate::resolve::base_name(old);
    if old.is_empty() || old == new || !body.contains(old) {
        return Ok(Renamed {
            body: body.to_string(),
            replacements: 0,
        });
    }
    if !is_valid_ident(new) {
        return Err(format!(
            "rename_symbol_body: `{new}` is not a valid Rust identifier"
        ));
    }
    let stream: TokenStream = body
        .parse()
        .map_err(|e| format!("rename_symbol_body: cannot tokenize body: {e}"))?;
    let mut matches = RenameMatches::default();
    let in_method = matches!(syn::parse_str::<syn::ImplItem>(body),
        Ok(syn::ImplItem::Fn(f)) if f.sig.receiver().is_some());
    collect(stream, false, in_method, old, &mut matches);
    // A caller with ordinary occurrences could refer to a free function with the same name.
    // The context-free rename API provides no target identity to disambiguate those forms.
    if is_definition || matches.ordinary.is_empty() {
        matches.ordinary.extend(matches.self_members);
    }

    let mut line_starts = vec![0usize];
    for (i, b) in body.bytes().enumerate() {
        if b == b'\n' {
            line_starts.push(i + 1);
        }
    }
    let mut edits: Vec<(usize, usize)> = Vec::new();
    for span in matches.ordinary {
        let start = byte_offset(&line_starts, body, span.start())
            .ok_or("rename_symbol_body: span outside body")?;
        let end = start + old.len();
        if body.get(start..end) != Some(old) {
            return Err(format!(
                "rename_symbol_body: token position mismatch at byte {start}"
            ));
        }
        edits.push((start, end));
    }
    edits.sort_unstable();
    edits.dedup();
    let mut out = String::with_capacity(body.len() + edits.len() * new.len());
    let mut last = 0;
    for (start, end) in &edits {
        out.push_str(&body[last..*start]);
        out.push_str(new);
        last = *end;
    }
    out.push_str(&body[last..]);
    Ok(Renamed {
        body: out,
        replacements: edits.len(),
    })
}

/// Editions [`format_renamed`] tries, in order: `2021`, then `2024` for bodies that only parse
/// there (let-chains).
const FMT_EDITIONS: &[&str] = &["2021", "2024"];

/// `rustfmt` a renamed body, so renaming to a longer identifier does not leave a line that
/// `cargo fmt --check` rejects. `SACE_RS_FMT_RENAME`: on by default, `0` / `off` disable it;
/// `SACE_RUSTFMT` picks the binary. Only ever a local, no-risk change: the ORIGINAL body must
/// already be rustfmt-stable under the same edition (nothing unrelated is reformatted), rustfmt
/// must accept the renamed body, and the result must keep exactly the same token sequence (a
/// reordered `use` list or a touched doc comment is refused). Any failure (no `rustfmt` on
/// `PATH`, a parse error) keeps the renamed body as is. `cwd` (the import root) is where
/// rustfmt finds the project's `rustfmt.toml`.
pub(crate) fn format_renamed(original: &str, renamed: &str, cwd: Option<&Path>) -> String {
    let off = matches!(
        std::env::var("SACE_RS_FMT_RENAME")
            .unwrap_or_default()
            .trim()
            .to_ascii_lowercase()
            .as_str(),
        "0" | "false" | "no" | "off"
    );
    if off || original == renamed {
        return renamed.to_string();
    }
    let rustfmt = std::env::var("SACE_RUSTFMT").unwrap_or_else(|_| "rustfmt".into());
    format_with(&rustfmt, original, renamed, cwd).unwrap_or_else(|| renamed.to_string())
}

/// [`format_renamed`] with an explicit `rustfmt`: `Some(formatted)` only when every guard holds.
fn format_with(rustfmt: &str, original: &str, renamed: &str, cwd: Option<&Path>) -> Option<String> {
    let edition = FMT_EDITIONS
        .iter()
        .find(|e| run_rustfmt(rustfmt, e, original, cwd).as_deref() == Some(original))?;
    let formatted = run_rustfmt(rustfmt, edition, renamed, cwd)?;
    (token_shape(&formatted)? == token_shape(renamed)?).then_some(formatted)
}

/// One `rustfmt --edition <edition>` over `body` on stdin. The trailing newline rustfmt adds is
/// dropped when `body` has none. `None` on any failure.
fn run_rustfmt(rustfmt: &str, edition: &str, body: &str, cwd: Option<&Path>) -> Option<String> {
    let mut cmd = sace_host::command(rustfmt);
    cmd.args(["--edition", edition, "--emit", "stdout", "--quiet"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let mut child = cmd.spawn().ok()?;
    let fed = child
        .stdin
        .take()
        .is_some_and(|mut stdin| stdin.write_all(body.as_bytes()).is_ok());
    let out = child.wait_with_output().ok()?;
    if !fed || !out.status.success() {
        return None;
    }
    let text = String::from_utf8(out.stdout).ok()?;
    if body.ends_with('\n') {
        return Some(text);
    }
    Some(text.strip_suffix('\n').map(str::to_string).unwrap_or(text))
}

/// The token sequence of `src`, ignoring all whitespace and plain comments (doc comments are
/// `#[doc]` tokens and do count). `None` when `src` does not tokenize.
fn token_shape(src: &str) -> Option<Vec<String>> {
    fn walk(stream: TokenStream, out: &mut Vec<String>) {
        for tok in stream {
            match tok {
                TokenTree::Group(g) => {
                    out.push(format!("{:?}", g.delimiter()));
                    walk(g.stream(), out);
                    out.push("end".into());
                }
                TokenTree::Ident(i) => out.push(i.to_string()),
                TokenTree::Punct(p) => out.push(p.as_char().to_string()),
                TokenTree::Literal(l) => out.push(l.to_string()),
            }
        }
    }
    let stream: TokenStream = src.parse().ok()?;
    let mut out = Vec::new();
    walk(stream, &mut out);
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rename(body: &str) -> Renamed {
        let r = rename_symbol_body(body, "calc", "compute", false).unwrap();
        proc_macro2::extra::invalidate_current_thread_spans();
        r
    }

    #[test]
    fn renames_only_identifier_tokens() {
        let body = "pub fn total(x: u32) -> u32 {\n    // calc in a comment\n    let s = \"calc\";\n    let c = 'c';\n    calc(x) + calc_extra(x) + self::calc(1) + crate::m::calc(2)\n}";
        let r = rename(body);
        assert_eq!(r.replacements, 3);
        assert_eq!(
            r.body,
            "pub fn total(x: u32) -> u32 {\n    // calc in a comment\n    let s = \"calc\";\n    let c = 'c';\n    compute(x) + calc_extra(x) + self::compute(1) + crate::m::compute(2)\n}"
        );
    }

    #[test]
    fn skips_fields_methods_lifetimes_and_doc_comments() {
        let body = "/// calls calc\nfn f<'calc>(s: &'calc S) -> u32 {\n    let v = S { calc: 1 };\n    s.calc + s.calc() + v.calc + calc(0)\n}";
        let r = rename(body);
        assert_eq!(r.replacements, 1, "{}", r.body);
        assert!(r.body.contains("s.calc + s.calc() + v.calc + compute(0)"));
        assert!(r.body.contains("/// calls calc"));
        assert!(r.body.contains("<'calc>"));
        assert!(r.body.contains("S { calc: 1 }"));
    }

    #[test]
    fn renames_calls_on_self_inside_a_method() {
        let body = "fn calc(&self, other: &Other) { self.calc::<u8>(); Self::calc(self); other.calc(); let _ = self.calc; }";
        let renamed = rename_symbol_body(body, "calc", "compute", true).unwrap();
        assert_eq!(renamed.replacements, 3);
        assert_eq!(
            renamed.body,
            "fn compute(&self, other: &Other) { self.compute::<u8>(); Self::compute(self); other.calc(); let _ = self.calc; }"
        );

        let caller = rename("fn caller(&self) { self.calc(); Self::calc(self); }");
        assert_eq!(
            caller.body,
            "fn caller(&self) { self.compute(); Self::compute(self); }"
        );

        let ordinary = rename("fn caller(&self) { calc(); self.calc(); Self::calc(self); }");
        assert_eq!(
            ordinary.body,
            "fn caller(&self) { compute(); self.calc(); Self::calc(self); }"
        );
    }

    #[test]
    fn renames_definitions_paths_ranges_and_macro_bodies() {
        let body = "pub fn calc(n: usize) -> Vec<usize> {\n    let xs = vec![calc_len(), 0..calc(n - 1).len()];\n    println!(\"calc={}\", calc(1).len());\n    xs\n}";
        let r = rename(body);
        assert_eq!(r.replacements, 3, "{}", r.body);
        assert!(r.body.starts_with("pub fn compute(n: usize)"));
        assert!(r.body.contains("0..compute(n - 1)"));
        assert!(r.body.contains("println!(\"calc={}\", compute(1).len())"));
        assert!(r.body.contains("calc_len()"));
    }

    #[test]
    fn preserves_multibyte_text_and_use_lines() {
        let body =
            "use crate::money::{calc, Money}; // ünïcødé calc\nfn g() -> u32 { /* é */ calc() }";
        let r = rename(body);
        assert_eq!(r.replacements, 2);
        assert_eq!(
            r.body,
            "use crate::money::{compute, Money}; // ünïcødé calc\nfn g() -> u32 { /* é */ compute() }"
        );
    }

    #[test]
    fn typed_let_bindings_are_renamed_with_their_uses() {
        let r = rename(
            "fn f() -> u32 {\n    let calc: u32 = 1;\n    let mut calc: u32 = calc + 1;\n    calc\n}",
        );
        assert_eq!(r.replacements, 4, "{}", r.body);
        assert!(!r.body.contains("calc"), "{}", r.body);
    }

    #[test]
    fn rejects_invalid_new_names_and_noops() {
        assert!(rename_symbol_body("fn calc() {}", "calc", "fn", false).is_err());
        assert!(rename_symbol_body("fn calc() {}", "calc", "1x", false).is_err());
        let same = rename_symbol_body("fn other() {}", "calc", "compute", false).unwrap();
        assert_eq!(same.replacements, 0);
        assert_eq!(same.body, "fn other() {}");
    }

    fn rustfmt_available() -> bool {
        sace_host::command("rustfmt")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    }

    /// A dir with no `rustfmt.toml` in it or above it: rustfmt's defaults (max width 100).
    fn plain_dir() -> std::path::PathBuf {
        let d = std::env::temp_dir().join(format!("sace-rs-fmt-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    /// Renaming `calc` to a longer name pushes a line past 100 columns: rustfmt re-wraps it,
    /// so `cargo fmt --check` stays green, and the token sequence is unchanged.
    #[test]
    fn longer_names_are_rustfmt_wrapped_after_rename() {
        if !rustfmt_available() {
            return;
        }
        let dir = plain_dir();
        let body = "pub fn total(x: u32) -> u32 {\n    calc(x) + calc(x + 1) + calc(x + 2) + calc(x + 3) + calc(x + 4) + calc(x + 5)\n}";
        assert_eq!(
            run_rustfmt("rustfmt", "2021", body, Some(&dir)).as_deref(),
            Some(body),
            "stable"
        );
        let renamed = rename_symbol_body(body, "calc", "compute_the_total", false)
            .unwrap()
            .body;
        proc_macro2::extra::invalidate_current_thread_spans();
        assert!(renamed.lines().any(|l| l.len() > 100), "{renamed}");
        let formatted = format_with("rustfmt", body, &renamed, Some(&dir)).expect("formatted");
        assert!(formatted.lines().all(|l| l.len() <= 100), "{formatted}");
        assert!(!formatted.ends_with('\n'));
        assert_eq!(token_shape(&formatted), token_shape(&renamed));
        assert_eq!(
            run_rustfmt("rustfmt", "2021", &formatted, Some(&dir)).as_deref(),
            Some(formatted.as_str()),
            "the result is itself rustfmt-stable"
        );
    }

    #[test]
    fn rustfmt_is_skipped_when_unsafe_or_unavailable() {
        if !rustfmt_available() {
            return;
        }
        let dir = plain_dir();
        // Not rustfmt-stable to begin with: never reformatted (no unrelated churn).
        let odd = "pub fn f() -> u32 {   calc( 1 )   }";
        let renamed = "pub fn f() -> u32 {   compute( 1 )   }";
        assert_eq!(format_with("rustfmt", odd, renamed, Some(&dir)), None);
        // No rustfmt binary: graceful no-op.
        let body = "pub fn f() -> u32 {\n    calc(1)\n}";
        let renamed = "pub fn f() -> u32 {\n    compute(1)\n}";
        assert_eq!(
            format_with("/nonexistent/rustfmt", body, renamed, Some(&dir)),
            None
        );
        // rustfmt would reorder a `use` list: a token change, refused.
        let use_line = "use crate::m::{Money, calc};";
        let renamed_use = "use crate::m::{Money, zzz_calc};";
        if run_rustfmt("rustfmt", "2021", use_line, Some(&dir)).as_deref() == Some(use_line) {
            let got = format_with("rustfmt", use_line, renamed_use, Some(&dir));
            assert!(
                got.is_none() || got.as_deref() == Some(renamed_use),
                "{got:?}"
            );
        }
        // Let-chains only parse under edition 2024: the 2021 attempt fails, 2024 formats it.
        let chain = "fn f(a: Option<u8>, b: Option<u8>) -> u8 {\n    if let Some(x) = a\n        && let Some(y) = b\n    {\n        return calc(x, y);\n    }\n    0\n}";
        let renamed_chain = chain.replace("calc", "compute");
        if run_rustfmt("rustfmt", "2024", chain, Some(&dir)).as_deref() == Some(chain) {
            assert_eq!(
                format_with("rustfmt", chain, &renamed_chain, Some(&dir)).as_deref(),
                Some(renamed_chain.as_str())
            );
        }
        assert_eq!(format_renamed(body, body, Some(&dir)), body, "no-op rename");
    }
}
