//! Boundary keys of one Rust item for `sace_engine::bridges`, appended to its contract surface
//! as `provides <key>` / `consumes <key>` lines:
//!
//! - `provides http:<VERB>:<path>`: Axum / Actix `.route("/p", get(h).post(h2))`, Actix
//!   `web::resource("/p")` and Actix / Rocket `#[get("/p")]` / `#[route("/p", method = "POST")]`;
//! - `consumes env:<NAME>`: `std::env::var("NAME")` / `env::var_os`, `dotenvy::var`, `env!` /
//!   `option_env!`;
//! - `consumes sql:table:<table>`: `FROM` / `JOIN` / `INTO` / `UPDATE` targets of SQL string
//!   literals (macro arguments such as `sqlx::query!("...")` included, doc comments excluded).
//!
//! Syntactic and deterministic; never fails (an unparsable body has no keys).

use proc_macro2::{TokenStream, TokenTree};
use std::collections::BTreeSet;
use syn::visit::Visit;
use syn::{Attribute, Expr, ExprCall, ExprMethodCall, Item, Lit, LitStr, Macro};

/// HTTP verbs a route attribute / method router can name.
const VERBS: &[&str] = &["get", "post", "put", "patch", "delete", "head", "options"];

/// Statement words a SQL string literal starts with.
const SQL_START: &[&str] = &[
    "select", "insert", "update", "delete", "with", "merge", "replace", "upsert",
];

/// Prefixes of the boundary lines inside a contract surface.
pub(crate) const LINE_PREFIXES: [&str; 2] = ["provides ", "consumes "];

/// `surface` without its boundary lines (the native Rust face).
pub(crate) fn strip_lines(surface: &str) -> String {
    surface
        .split('\n')
        .filter(|l| !LINE_PREFIXES.iter().any(|p| l.starts_with(p)))
        .collect::<Vec<_>>()
        .join("\n")
}

/// `native` followed by one line per boundary key of `item` (sorted).
pub(crate) fn with_lines(native: String, item: &Item) -> String {
    let lines = boundary_lines(item);
    if lines.is_empty() {
        native
    } else {
        format!("{native}\n{}", lines.join("\n"))
    }
}

/// Append boundary keys detected inside an associated item.
pub(crate) fn with_impl_lines(native: String, item: &syn::ImplItem) -> String {
    let mut visitor = Facts::default();
    visitor.visit_impl_item(item);
    if visitor.lines.is_empty() {
        native
    } else {
        let lines = visitor.lines.into_iter().collect::<Vec<_>>().join("\n");
        format!("{native}\n{lines}")
    }
}

/// Sorted `provides` / `consumes` lines of `item`.
pub(crate) fn boundary_lines(item: &Item) -> Vec<String> {
    let mut v = Facts::default();
    v.visit_item(item);
    v.lines.into_iter().collect()
}

#[derive(Default)]
struct Facts {
    lines: BTreeSet<String>,
}

fn route_key(method: &str, path: &str) -> Option<String> {
    if !path.starts_with('/') || path.len() > 512 || path.contains(char::is_whitespace) {
        return None;
    }
    let verb = if VERBS.contains(&method.to_ascii_lowercase().as_str()) {
        method.to_ascii_uppercase()
    } else {
        "*".to_string()
    };
    Some(format!("http:{verb}:{path}"))
}

fn env_key(name: &str) -> Option<String> {
    let ok = name.len() <= 128
        && name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.');
    ok.then(|| format!("env:{name}"))
}

fn sql_ident(raw: &str) -> Option<String> {
    let t = raw.trim_matches(|c| matches!(c, '"' | '`' | '[' | ']'));
    let ok = !t.is_empty()
        && t.len() <= 128
        && t.chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && t.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$');
    ok.then(|| t.to_ascii_lowercase())
}

/// `sql:table:` keys of one SQL statement text (the rules of
/// `sace_engine::bridges::sql_tables_of_statement`).
pub(crate) fn sql_tables(sql: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let first = sql
        .split(|c: char| c.is_whitespace() || matches!(c, ';' | '(' | ')' | ','))
        .find(|w| !w.is_empty());
    if !first.is_some_and(|w| SQL_START.contains(&w.to_ascii_lowercase().as_str())) {
        return out;
    }
    let lower = sql.to_ascii_lowercase();
    for kw in ["from", "join", "into", "update"] {
        let mut from = 0;
        while let Some(pos) = lower[from..].find(kw) {
            let at = from + pos;
            from = at + kw.len();
            let prev = at.checked_sub(1).map(|p| lower.as_bytes()[p]);
            let before_ok = prev.is_none_or(|b| !b.is_ascii_alphanumeric() && b != b'_');
            let after_ok = lower
                .as_bytes()
                .get(from)
                .is_some_and(u8::is_ascii_whitespace);
            if !before_ok || !after_ok {
                continue;
            }
            let mut rest = &sql[from..];
            loop {
                let t = rest.trim_start();
                let len = t
                    .find(|c: char| {
                        !(c.is_ascii_alphanumeric()
                            || matches!(c, '_' | '$' | '.' | '"' | '`' | '[' | ']'))
                    })
                    .unwrap_or(t.len());
                let name = &t[..len];
                let after = t[len..].trim_start();
                if name.is_empty() || (kw != "into" && after.starts_with('(')) {
                    break;
                }
                if matches!(
                    name.to_ascii_lowercase().as_str(),
                    "select" | "lateral" | "only"
                ) {
                    break;
                }
                if let Some(t) = sql_ident(name.rsplit('.').next().unwrap_or(name)) {
                    out.insert(format!("sql:table:{t}"));
                }
                if kw != "from" {
                    break;
                }
                let end = after.find([',', '(', ')', ';']).unwrap_or(after.len());
                if after[end..].starts_with(',') && after[..end].split_whitespace().count() <= 2 {
                    rest = &after[end + 1..];
                } else {
                    break;
                }
            }
        }
    }
    out
}

/// Last path segment of a call's callee (`std::env::var` -> `["env", "var"]`, last two).
fn callee_tail(func: &Expr) -> Vec<String> {
    let Expr::Path(p) = func else {
        return Vec::new();
    };
    let segs: Vec<String> = p
        .path
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    segs[segs.len().saturating_sub(2)..].to_vec()
}

fn first_str_arg<'a>(args: impl IntoIterator<Item = &'a Expr>) -> Option<String> {
    match args.into_iter().next()? {
        Expr::Lit(l) => match &l.lit {
            Lit::Str(s) => Some(s.value()),
            _ => None,
        },
        _ => None,
    }
}

/// Every string literal of a token stream (macro arguments), groups included.
fn token_strings(tokens: TokenStream, out: &mut Vec<String>) {
    for tt in tokens {
        match tt {
            TokenTree::Group(g) => token_strings(g.stream(), out),
            TokenTree::Literal(l) => {
                if let Lit::Str(s) = Lit::new(l) {
                    out.push(s.value());
                }
            }
            _ => {}
        }
    }
}

/// Verbs named anywhere in an Axum / Actix method-router expression (`get(h).post(h2)`,
/// `routing::get(h)`, `web::get().to(h)`).
fn router_verbs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call(c) => {
            if let Some(last) = callee_tail(&c.func).last()
                && VERBS.contains(&last.as_str())
            {
                out.insert(last.clone());
            }
            for a in &c.args {
                router_verbs(a, out);
            }
        }
        Expr::MethodCall(m) => {
            let name = m.method.to_string();
            if VERBS.contains(&name.as_str()) {
                out.insert(name);
            }
            router_verbs(&m.receiver, out);
        }
        _ => {}
    }
}

impl Facts {
    fn sql(&mut self, text: &str) {
        let lower = text.to_ascii_lowercase();
        if ["select", "insert", "update", "delete"]
            .iter()
            .any(|w| lower.contains(w))
        {
            for k in sql_tables(text) {
                self.lines.insert(format!("consumes {k}"));
            }
        }
    }

    fn env(&mut self, name: Option<&str>) {
        if let Some(k) = name.and_then(env_key) {
            self.lines.insert(format!("consumes {k}"));
        }
    }

    fn route(&mut self, method: &str, path: &str) {
        if let Some(k) = route_key(method, path) {
            self.lines.insert(format!("provides {k}"));
        }
    }
}

impl<'ast> Visit<'ast> for Facts {
    /// Route attributes (`#[get("/p")]`, `#[route("/p", method = "POST")]`); doc comments and
    /// other attributes are never read as SQL.
    fn visit_attribute(&mut self, attr: &'ast Attribute) {
        let Some(verb) = attr.path().segments.last().map(|s| s.ident.to_string()) else {
            return;
        };
        if !(VERBS.contains(&verb.as_str()) || verb == "route") {
            return;
        }
        let syn::Meta::List(list) = &attr.meta else {
            return;
        };
        let mut strings = Vec::new();
        token_strings(list.tokens.clone(), &mut strings);
        let Some(path) = strings.first() else {
            return;
        };
        if verb == "route" {
            let methods: Vec<&String> = strings
                .iter()
                .skip(1)
                .filter(|s| VERBS.contains(&s.to_ascii_lowercase().as_str()))
                .collect();
            if methods.is_empty() {
                self.route("*", path);
            }
            for m in methods {
                self.route(m, path);
            }
        } else {
            self.route(&verb, path);
        }
    }

    fn visit_expr_call(&mut self, call: &'ast ExprCall) {
        let tail = callee_tail(&call.func);
        let tail: Vec<&str> = tail.iter().map(String::as_str).collect();
        match tail.as_slice() {
            [.., "env" | "dotenvy" | "dotenv", "var" | "var_os"] => {
                self.env(first_str_arg(&call.args).as_deref());
            }
            [.., "resource"] => {
                if let Some(p) = first_str_arg(&call.args) {
                    self.route("*", &p);
                }
            }
            _ => {}
        }
        syn::visit::visit_expr_call(self, call);
    }

    fn visit_expr_method_call(&mut self, call: &'ast ExprMethodCall) {
        if call.method == "route"
            && let Some(path) = first_str_arg(&call.args)
        {
            let mut verbs = BTreeSet::new();
            if let Some(handler) = call.args.iter().nth(1) {
                router_verbs(handler, &mut verbs);
            }
            if verbs.is_empty() {
                self.route("*", &path);
            }
            for v in verbs {
                self.route(&v, &path);
            }
        }
        syn::visit::visit_expr_method_call(self, call);
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        let name = mac
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        let mut strings = Vec::new();
        token_strings(mac.tokens.clone(), &mut strings);
        if matches!(name.as_str(), "env" | "option_env") {
            self.env(strings.first().map(String::as_str));
            return;
        }
        for s in &strings {
            self.sql(s);
        }
    }

    fn visit_lit_str(&mut self, lit: &'ast LitStr) {
        self.sql(&lit.value());
    }
}

#[cfg(test)]
mod tests {
    use super::{boundary_lines, sql_tables, strip_lines, with_lines};
    use crate::extract::{parse_single_item, surface_for};

    fn lines(body: &str) -> Vec<String> {
        boundary_lines(&parse_single_item(body).unwrap())
    }

    #[test]
    fn axum_actix_and_rocket_routes() {
        let axum = "pub fn app() -> Router {\n    Router::new()\n        .route(\"/api/orders/:id\", get(show).delete(remove))\n        .route(\"/health\", routing::get(ok))\n        .route(\"/any\", any_service(svc))\n}";
        assert_eq!(
            lines(axum),
            [
                "provides http:*:/any",
                "provides http:DELETE:/api/orders/:id",
                "provides http:GET:/api/orders/:id",
                "provides http:GET:/health",
            ]
        );
        let actix = "#[post(\"/orders\")]\nasync fn create(body: web::Json<Order>) -> impl Responder { HttpResponse::Ok() }";
        assert_eq!(lines(actix), ["provides http:POST:/orders"]);
        let rocket = "#[get(\"/orders/<id>\", format = \"json\")]\nfn one(id: u32) -> Json<Order> { todo() }";
        assert_eq!(lines(rocket), ["provides http:GET:/orders/<id>"]);
        let res = "fn cfg(c: &mut web::ServiceConfig) { c.service(web::resource(\"/carts\").route(web::put().to(put_cart))); }";
        assert_eq!(lines(res), ["provides http:*:/carts"]);
        let multi = "#[route(\"/x\", method = \"GET\", method = \"HEAD\")]\nasync fn x() {}";
        assert_eq!(
            lines(multi),
            ["provides http:GET:/x", "provides http:HEAD:/x"]
        );
    }

    #[test]
    fn env_reads_and_sql_literals() {
        let body = "/// Select rows from the docs table (doc comments are prose).\nfn load() -> Result<(), E> {\n    let key = std::env::var(\"STRIPE_KEY\")?;\n    let url = env::var_os(\"DATABASE_URL\");\n    let v = env!(\"CARGO_PKG_VERSION\");\n    let name = format!(\"SELECT {}\", 1);\n    sqlx::query!(\"SELECT id FROM orders o JOIN customers c ON c.id = o.cid WHERE o.id = $1\", id);\n    conn.execute(r#\"INSERT INTO audit_log (k) VALUES (?1)\"#, [key])?;\n    let other = std::env::var(name);\n    Ok(())\n}";
        assert_eq!(
            lines(body),
            [
                "consumes env:CARGO_PKG_VERSION",
                "consumes env:DATABASE_URL",
                "consumes env:STRIPE_KEY",
                "consumes sql:table:audit_log",
                "consumes sql:table:customers",
                "consumes sql:table:orders",
            ]
        );
        assert_eq!(
            sql_tables("select * from a, b x where x.id = 1"),
            ["sql:table:a".to_string(), "sql:table:b".to_string()]
                .into_iter()
                .collect()
        );
        assert!(sql_tables("Updated from the server").is_empty());
        assert!(sql_tables("SELECT * FROM (SELECT 1) t").is_empty());
    }

    #[test]
    fn surfaces_carry_lines_and_strip_back_to_the_native_face() {
        let body =
            "pub fn key() -> String {\n    std::env::var(\"STRIPE_KEY\").unwrap_or_default()\n}";
        let surface = surface_for(body);
        assert_eq!(surface, "pub fn key() -> String;\nconsumes env:STRIPE_KEY");
        assert_eq!(strip_lines(&surface), "pub fn key() -> String;");
        let plain = "pub fn two() -> u32 {\n    2\n}";
        assert_eq!(surface_for(plain), "pub fn two() -> u32;");
        let item = parse_single_item(plain).unwrap();
        assert_eq!(with_lines("x".into(), &item), "x");
    }
}
