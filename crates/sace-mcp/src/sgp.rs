//! Declarative orchestration over canonical MCP tools.

use crate::sgp_session::{HandleLookup, SgpSessionState};
use crate::{McpServer, ToolResponse, stage_batch::merge_warnings};
use sace_engine::WarningDelivery;
use serde::Deserialize;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
#[serde(default, deny_unknown_fields)]
struct TxOptions {
    #[serde(rename = "ref")]
    ref_name: Option<String>,
    tx_id: Option<u64>,
    intent: Option<String>,
    auto_rebase: bool,
    auto_abort_on_error: bool,
    keep_tx_on_error: bool,
}

impl Default for TxOptions {
    fn default() -> Self {
        Self {
            ref_name: None,
            tx_id: None,
            intent: None,
            auto_rebase: true,
            auto_abort_on_error: true,
            keep_tx_on_error: false,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    #[serde(default)]
    tx: TxOptions,
    steps: Vec<Value>,
}

#[derive(Deserialize)]
struct Step {
    id: Option<String>,
    op: Op,
    #[serde(flatten)]
    args: Map<String, Value>,
}

#[derive(Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum Op {
    Head,
    Branch,
    List,
    Search,
    Grep,
    Callers,
    Read,
    Neighborhood,
    Diff,
    Edit,
    Create,
    Delete,
    Rename,
    Imports,
    Test,
    TestStatus,
    Rebase,
    Commit,
    Abort,
    WriteFile,
    Pr,
    Merge,
    Move,
    Preview,
    Impacted,
    ExportGit,
}

impl Op {
    pub(crate) const NAMES: [&str; 26] = [
        "list",
        "head",
        "branch",
        "search",
        "grep",
        "callers",
        "read",
        "neighborhood",
        "diff",
        "edit",
        "create",
        "delete",
        "rename",
        "imports",
        "test",
        "test_status",
        "rebase",
        "commit",
        "abort",
        "write_file",
        "pr",
        "merge",
        "move",
        "preview",
        "impacted",
        "export_git",
    ];

    fn needs_tx(self) -> bool {
        matches!(
            self,
            Self::Edit
                | Self::Create
                | Self::Delete
                | Self::Rename
                | Self::Imports
                | Self::Rebase
                | Self::Commit
                | Self::Abort
                | Self::WriteFile
                | Self::Move
                | Self::Preview
        )
    }

    fn tool(self, container: bool, args: &Map<String, Value>, in_tx: bool) -> &'static str {
        match self {
            Self::Head => "head",
            Self::Branch if args.get("action").and_then(Value::as_str) == Some("create") => {
                "create_branch"
            }
            Self::Branch => "list_branches",
            Self::List => "list_containers",
            Self::Search => "search_symbols",
            Self::Grep => "grep_graph",
            Self::Callers => "callers",
            Self::Read if container => "read_container",
            Self::Read => "read_symbols",
            Self::Neighborhood => "read_neighborhood",
            Self::Diff
                if in_tx
                    && !["from", "to", "commit_id"]
                        .iter()
                        .any(|key| args.contains_key(*key)) =>
            {
                "diff_tx"
            }
            Self::Diff => "diff_refs",
            Self::Edit if args.contains_key("old") || args.contains_key("new") => {
                "replace_in_symbol"
            }
            Self::Edit => "write_symbol",
            Self::Create if container => "create_container",
            Self::Create => "create_symbol",
            Self::Delete if container => "delete_container",
            Self::Delete => "delete_symbol",
            Self::Rename => "rename_symbol",
            Self::Imports => "update_container_imports",
            Self::Test => "run_tests",
            Self::TestStatus => "test_status",
            Self::Rebase => "rebase_tx",
            Self::Commit => "commit",
            Self::Abort => "abort",
            Self::WriteFile => "write_file",
            Self::Pr => "export_pr",
            Self::Merge => "merge_branches",
            Self::Move if args.get("dry_run").and_then(Value::as_bool) == Some(true) => {
                "plan_move_containers"
            }
            Self::Move => "move_containers",
            Self::Preview => "preview_tx",
            Self::Impacted => "find_impacted_tests",
            Self::ExportGit => "export_git",
        }
    }
}

struct Failure {
    code: &'static str,
    reason: String,
    fix_hint: &'static str,
    detail: Option<Box<Value>>,
}

impl Failure {
    fn new(code: &'static str, reason: impl Into<String>, fix_hint: &'static str) -> Self {
        Self {
            code,
            reason: reason.into(),
            fix_hint,
            detail: None,
        }
    }

    fn input(reason: impl Into<String>) -> Self {
        Self::new(
            "invalid_arguments",
            reason,
            "Follow the sgp operation's argument shape and set ref or tx_id under tx.",
        )
    }

    fn from_tool(tool: &str, detail: Value) -> Self {
        let reason = detail["error"]
            .as_str()
            .or_else(|| detail.pointer("/error/message").and_then(Value::as_str))
            .unwrap_or("the operation returned an unsuccessful result");
        let (code, hint) = match detail["code"].as_str() {
            _ if detail.get("hot_symbol").is_some() => (
                "conflict",
                "Repeated write conflicts on a hot symbol: inspect detail.hot_symbol.head_diff_preview, land a smaller slice, or split the hot symbol before retrying.",
            ),
            _ if has_conflicts(&detail) => (
                "conflict",
                "Inspect the conflicting symbols or containers in detail before retrying.",
            ),
            _ if clean_base_drift(&detail) => (
                "needs_rebase",
                "Refresh the transaction base and retry commit.",
            ),
            Some("test_pending") => (
                "test_pending",
                "Poll the queued test with test_status before committing this transaction.",
            ),
            Some("test_gate_failed") => (
                "test_gate_failed",
                "Fix the failure and run tests again in the retained transaction.",
            ),
            Some("test_stale") => (
                "test_stale",
                "Rebase the retained transaction and rerun tests before committing.",
            ),
            Some("test_job_not_found") => (
                "test_job_not_found",
                "Run tests again in the retained transaction if this job cannot be resumed.",
            ),
            Some("test_queue_full") => (
                "test_queue_full",
                "Retry the test later in the retained transaction.",
            ),
            Some("forbidden") => (
                "forbidden",
                "Use credentials with the required role and a transaction owned by your session.",
            ),
            Some("lease_expired") => (
                "lease_expired",
                "Open a new transaction and retry the operation.",
            ),
            Some("write_conflict" | "stale_read_conflict") => (
                "conflict",
                "Read the fresh symbols in detail, resolve the conflicting changes and retry.",
            ),
            _ if tool == "run_tests" && reason.starts_with("no test suite `") => (
                "unknown_test_suite",
                "Use a configured suite name or supply command: cargo with args: [test, -p, crate].",
            ),
            _ if tool == "run_tests" && detail["passed"] == false => (
                "test_failed",
                "Inspect the test output, fix the staged code, then rerun the pipeline.",
            ),
            _ if tool == "begin_tx" || reason.contains("ref not found") => (
                "invalid_ref",
                "Check tx.ref and use an existing branch for a new transaction.",
            ),
            _ => (
                "step_failed",
                "Inspect detail for the canonical tool's error and correct the step.",
            ),
        };
        Self {
            code,
            reason: reason.to_owned(),
            fix_hint: hint,
            detail: Some(Box::new(detail)),
        }
    }
}

fn resolve_refs(
    value: &mut Value,
    prior: &BTreeMap<String, usize>,
    results: &[Value],
) -> Result<(), Failure> {
    match value {
        Value::String(text) if text.starts_with('$') => {
            let Some((id, field)) = text[1..].split_once('.') else {
                return Ok(());
            };
            if !valid_id(id) || !valid_id(field) {
                return Ok(());
            }
            *value = prior
                .get(id)
                .and_then(|index| results[*index]["result"].get(field))
                .cloned()
                .ok_or_else(|| {
                    Failure::new(
                        "bad_step_reference",
                        format!("unknown result field: {text}"),
                        "Use $step_id.field to reference a field from an earlier named step.",
                    )
                })?;
        }
        Value::Object(fields) => {
            for item in fields.values_mut() {
                resolve_refs(item, prior, results)?;
            }
        }
        Value::Array(items) => {
            for item in items {
                resolve_refs(item, prior, results)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn valid_id(id: &str) -> bool {
    !id.is_empty()
        && id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

struct Pipeline<'session, D> {
    dispatch: D,
    hosted_test_queue: bool,
    tx: TxOptions,
    warnings: WarningDelivery,
    active_siblings: Option<Value>,
    session: &'session mut SgpSessionState,
    active_ref: String,
    created_branch: bool,
    prior: BTreeMap<String, usize>,
    schemas: Value,
    results: Vec<Value>,
}

impl<D: FnMut(&str, Value) -> ToolResponse> Pipeline<'_, D> {
    fn invoke(&mut self, tool: &str, params: Value) -> ToolResponse {
        let mut reply = (self.dispatch)(tool, params);
        merge_warnings(&mut self.warnings, std::mem::take(&mut reply.warnings));
        reply
    }

    fn resolve_symbol(&mut self, selector: &str) -> Result<String, Failure> {
        if selector.starts_with("@s") {
            return match self.session.get_handle(selector) {
                HandleLookup::Found(id) => Ok(id),
                HandleLookup::Evicted => Err(Failure::new(
                    "stale_handle",
                    format!("evicted symbol handle: {selector}"),
                    "This handle was evicted from the session cache; re-read the symbol or use path::Name.",
                )),
                HandleLookup::Unknown => Err(Failure::new(
                    "unknown_handle",
                    format!("unknown symbol handle: {selector}"),
                    "Use a handle returned in this session, or use a symbol ID.",
                )),
            };
        }
        let Some((path, selector_name)) = selector.split_once("::") else {
            return Ok(selector.to_owned());
        };
        resolve_outline_selector(self, path, selector_name)
    }

    fn prepare(
        &mut self,
        op: Op,
        mut args: Map<String, Value>,
    ) -> Result<(&'static str, Value), Failure> {
        if op == Op::Test {
            normalize_test_cmd(&mut args)?;
            normalize_test_args(&mut args)?;
        }
        if op == Op::Merge && crate::branches::validate_branch_name(&self.active_ref).is_ok() {
            args.entry("target_ref".to_owned())
                .or_insert_with(|| json!(self.active_ref));
        }
        let container = match args.remove("scope") {
            None => {
                matches!(op, Op::Imports)
                    || matches!(op, Op::Read | Op::Delete)
                        && ["path", "paths", "container_id", "container_ids"]
                            .iter()
                            .any(|k| args.contains_key(*k))
                    || op == Op::Create && args.contains_key("path") && !args.contains_key("body")
            }
            Some(Value::String(scope)) if matches!(op, Op::Read | Op::Create | Op::Delete) => {
                match scope.as_str() {
                    "container" | "file" => true,
                    "symbol" => false,
                    _ => return Err(Failure::input("scope must be symbol, container or file")),
                }
            }
            Some(_) => {
                return Err(Failure::input(
                    "scope is valid only for read, create and delete",
                ));
            }
        };
        let tx_id = self.tx.tx_id;
        let tool = op.tool(container, &args, tx_id.is_some());
        if tool == "plan_move_containers" {
            // The dry-run tool has no `dry_run` field: it is implied by the routing above.
            // Nor `validate`: a plan stages nothing to check.
            args.remove("dry_run");
            args.remove("validate");
        }
        if op == Op::Branch {
            match args.remove("action").as_ref().and_then(Value::as_str) {
                Some("list") => {}
                Some("create") if args.contains_key("from_ref") => {}
                Some("create") => return Err(Failure::input("branch create requires from_ref")),
                _ => return Err(Failure::input("branch action must be list or create")),
            }
        }
        if args.contains_key("tx_id") || args.contains_key("ref") {
            return Err(Failure::input("set tx_id and ref under tx, not on a step"));
        }
        match tool {
            "search_symbols" | "grep_graph" => {
                if let Some(prefix) = args.remove("prefix")
                    && args.insert("path_prefix".into(), prefix).is_some()
                {
                    return Err(Failure::input("use prefix or path_prefix"));
                }
            }
            "create_container" if args.contains_key("body") => {
                return Err(Failure::new(
                    "invalid_arguments",
                    "a container has no body",
                    "Create the container first. Then create one symbol per declaration with scope: symbol, the same path, display_name, kind and body.",
                ));
            }
            _ => {}
        }
        normalize_targets(self, op, tool, &mut args)?;
        let schema = canonical_schema(&self.schemas, tool)?;
        let tx_scoped = op.needs_tx()
            || tool == "diff_tx"
            || tx_id.is_some() && schema["properties"].get("tx_id").is_some();
        if tx_scoped {
            let id =
                tx_id.ok_or_else(|| Failure::input("this step requires an open transaction"))?;
            args.insert("tx_id".into(), json!(id));
        } else if schema["properties"].get("ref").is_some() {
            args.insert("ref".into(), json!(self.active_ref));
        } else if tool == "diff_refs" && !args.contains_key("commit_id") {
            args.entry("to".to_owned())
                .or_insert_with(|| json!(self.active_ref));
        }
        validate_args(tool, schema, &args)?;
        Ok((tool, Value::Object(args)))
    }

    fn execute(&mut self, mut step: Step) -> Result<Value, Failure> {
        let op = step.op;
        if op == Op::TestStatus {
            return poll_hosted_test(self, step.args);
        }
        let list_limit = take_list_limit(op, &mut step.args)?;
        let routed = op == Op::Edit
            && step.args.contains_key("path")
            && !step.args.contains_key("target")
            && !step.args.contains_key("symbol_id");
        let (tool, mut params) = if routed {
            prepare_file_edit(self, &step.args)?
        } else {
            self.prepare(op, step.args)?
        };
        if op == Op::Test && params.get("suite").is_some() {
            params["sgp_cargo_suite_fallback"] = json!(true);
        }
        if op == Op::Test && self.hosted_test_queue && self.tx.tx_id.is_some() {
            params["queue_on_busy"] = json!(true);
        }
        let routed_id = routed
            .then(|| params["symbol_id"].as_str().map(str::to_owned))
            .flatten();
        let branch = (tool == "create_branch")
            .then(|| params["name"].as_str().map(str::to_owned))
            .flatten();
        let write_path = (op == Op::WriteFile)
            .then(|| params["path"].as_str().map(str::to_owned))
            .flatten();
        let omit_bodies = tool == "read_symbols" && params["bodies"] == false;
        let paths_only = op == Op::List && params["paths_only"] == true;
        if tool == "read_symbols"
            && let Some(args) = params.as_object_mut()
        {
            args.remove("bodies");
        }
        let mut result = if op == Op::Commit {
            self.commit(&params)?
        } else {
            let reply = self.invoke(tool, params);
            check_reply(tool, reply)?
        };
        limit_list_reply(&mut result, list_limit);
        if let Some(id) = routed_id {
            result["handle"] = json!(self.session.insert_handle(&id));
            result["routed_symbol_id"] = json!(id);
        }
        if let Some(name) = branch {
            self.session.set_active_ref(&name);
            self.created_branch = true;
            if self.tx.tx_id.is_none() {
                self.active_ref = name;
            }
        }
        if matches!(op, Op::Commit | Op::Abort) {
            self.tx.tx_id = None;
        }
        if omit_bodies && let Some(entries) = result["symbols"].as_array_mut() {
            for entry in entries {
                if let Some(symbol) = entry["symbol"].as_object_mut() {
                    symbol.remove("body");
                }
            }
        }
        if matches!(
            op,
            Op::List
                | Op::Search
                | Op::Grep
                | Op::Callers
                | Op::Read
                | Op::Neighborhood
                | Op::Create
                | Op::WriteFile
                | Op::Impacted
        ) {
            let mut ids = BTreeSet::new();
            let mut paths = BTreeSet::new();
            let items = if op == Op::Callers {
                &mut result["callers"]
            } else {
                &mut result
            };
            annotate_result(self.session, items, &mut ids, &mut paths);
            paths.extend(write_path);
            if paths_only && let Some(entries) = result["containers"].as_array() {
                paths.extend(entries.iter().filter_map(Value::as_str).map(str::to_owned));
            }
            if let Some(fields) = result.as_object_mut() {
                fields.insert("symbol_ids".into(), json!(ids));
                fields.insert("paths".into(), json!(paths));
            }
        }
        Ok(result)
    }

    fn commit(&mut self, params: &Value) -> Result<Value, Failure> {
        let mut reply = self.invoke("commit", params.clone());
        let mut retries = 0;
        if self.tx.auto_rebase {
            for _ in 0..3 {
                if reply.ok || !clean_base_drift(&reply.result) {
                    break;
                }
                let rebased = self.invoke("rebase_tx", json!({ "tx_id": self.tx.tx_id }));
                if !rebased.ok || has_conflicts(&rebased.result) {
                    return Err(Failure::from_tool("rebase_tx", rebased.result));
                }
                retries += 1;
                reply = self.invoke("commit", params.clone());
            }
        }
        if retries > 0
            && let Some(result) = reply.result.as_object_mut()
        {
            result.insert("auto_rebase_retries".into(), json!(retries));
        }
        check_reply("commit", reply)
    }

    fn finish(mut self, error: Option<(usize, &str, Failure)>) -> ToolResponse {
        let ok = error.is_none();
        let mut result = json!({ "steps": std::mem::take(&mut self.results) });
        if let Some((index, op, failure)) = error {
            result["error"] = json!({
                "code": failure.code, "step_index": index, "op": op,
                "reason": failure.reason, "fix_hint": failure.fix_hint,
                "valid_ops": Op::NAMES, "detail": failure.detail,
            });
            if self.tx.auto_abort_on_error
                && op != "test_status"
                && !self.tx.keep_tx_on_error
                && !matches!(
                    failure.code,
                    "test_pending" | "test_gate_failed" | "test_stale" | "test_queue_full"
                )
                && let Some(id) = self.tx.tx_id
            {
                let reply = self.invoke("abort", json!({ "tx_id": id }));
                if reply.ok {
                    self.tx.tx_id = None;
                } else {
                    result["cleanup_error"] = reply.result;
                }
            }
        }
        if let Some(siblings) = self.active_siblings {
            result["active_siblings"] = siblings;
        }
        result["tx_alive"] = json!(self.tx.tx_id.is_some());
        if let Some(id) = self.tx.tx_id {
            result["tx_id"] = json!(id);
        }
        ToolResponse {
            ok,
            warnings: self.warnings,
            result,
        }
    }
}

fn normalize_targets<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    op: Op,
    tool: &str,
    args: &mut Map<String, Value>,
) -> Result<(), Failure> {
    let single = args.remove("target");
    let multi = args.remove("targets");
    if single.is_some() && multi.is_some() {
        return Err(Failure::input("use one of target or targets"));
    }
    if let Some(target) = single {
        let target = target
            .as_str()
            .ok_or_else(|| Failure::input("target must be a string"))?;
        let (field, value) = match tool {
            "read_container"
            | "create_container"
            | "create_symbol"
            | "delete_container"
            | "update_container_imports" => {
                if args.contains_key("path") || args.contains_key("container_id") {
                    return Err(Failure::input("use target, path or container_id"));
                }
                let field = if target.starts_with("ctr_") && tool != "create_container" {
                    "container_id"
                } else {
                    "path"
                };
                (field, json!(target))
            }
            "read_symbols" | "read_neighborhood" | "find_impacted_tests" => {
                ("symbol_ids", json!([target]))
            }
            "callers" | "write_symbol" | "replace_in_symbol" | "delete_symbol"
            | "rename_symbol" | "diff_tx" => ("symbol_id", json!(target)),
            _ => return Err(Failure::input("target is unsupported for this operation")),
        };
        if args.insert(field.into(), value).is_some() {
            return Err(Failure::input(format!("use target or {field}")));
        }
    }
    if let Some(targets) = multi {
        let field = match tool {
            "read_container" => "paths",
            "read_symbols" | "read_neighborhood" | "find_impacted_tests" => "symbol_ids",
            _ => {
                return Err(Failure::input(
                    "targets is supported only for read, neighborhood and impacted",
                ));
            }
        };
        if args.insert(field.into(), targets).is_some() {
            return Err(Failure::input(format!("use targets or {field}")));
        }
    }
    if matches!(op, Op::Create | Op::Delete | Op::Imports | Op::Read)
        && ["path", "paths", "container_id", "container_ids"]
            .into_iter()
            .filter(|key| args.contains_key(*key))
            .count()
            > 1
    {
        return Err(Failure::input("specify one container selector"));
    }
    for key in ["symbol_id", "before_symbol_id", "after_symbol_id"] {
        // create_symbol accepts a caller-assigned ID as data, not a lookup selector.
        if key == "symbol_id" && tool == "create_symbol" {
            continue;
        }
        if let Some(value) = args.get_mut(key) {
            let target = value
                .as_str()
                .ok_or_else(|| Failure::input(format!("{key} must be a string")))?;
            *value = json!(pipeline.resolve_symbol(target)?);
        }
    }
    if let Some(value) = args.get_mut("symbol_ids") {
        let items = value
            .as_array_mut()
            .ok_or_else(|| Failure::input("targets must be an array of strings"))?;
        for target in items {
            let id = target
                .as_str()
                .ok_or_else(|| Failure::input("targets must contain strings"))?;
            *target = json!(pipeline.resolve_symbol(id)?);
        }
    }
    Ok(())
}

fn canonical_schema<'a>(schemas: &'a Value, tool: &str) -> Result<&'a Value, Failure> {
    schemas
        .as_array()
        .into_iter()
        .flatten()
        .find(|schema| schema["name"] == tool)
        .and_then(|tool| tool.get("inputSchema"))
        .ok_or_else(|| Failure::input(format!("tool schema unavailable: {tool}")))
}

fn value_matches(value: &Value, schema: &Value) -> bool {
    let typed = match schema["type"].as_str() {
        Some("boolean") => value.is_boolean(),
        Some("string") => value.is_string(),
        Some("integer") => value.as_u64().is_some(),
        Some("array") => value.as_array().is_some_and(|items| {
            items.len()
                >= schema["minItems"]
                    .as_u64()
                    .map_or(0, |n| usize::try_from(n).unwrap_or(usize::MAX))
                && items
                    .iter()
                    .all(|item| value_matches(item, &schema["items"]))
        }),
        Some("object") => value.as_object().is_some_and(|fields| {
            // Free-form maps (`additionalProperties` only, e.g. merge resolutions) keep any shape.
            let Some(properties) = schema["properties"].as_object() else {
                return true;
            };
            schema["required"]
                .as_array()
                .into_iter()
                .flatten()
                .all(|key| key.as_str().is_some_and(|key| fields.contains_key(key)))
                && fields.iter().all(|(key, item)| {
                    properties
                        .get(key)
                        .is_none_or(|rule| value_matches(item, rule))
                })
        }),
        _ => true,
    };
    typed
        && schema["enum"]
            .as_array()
            .is_none_or(|choices| choices.contains(value))
}

fn validate_args(tool: &str, schema: &Value, args: &Map<String, Value>) -> Result<(), Failure> {
    for (key, value) in args {
        if let Some(max) = schema["properties"][key]["maxItems"].as_u64()
            && value
                .as_array()
                .is_some_and(|items| items.len() as u64 > max)
        {
            return Err(Failure::input(format!(
                "{tool}: {key} accepts at most {max} items"
            )));
        }
        if tool == "read_symbols" && key == "bodies" {
            if !value.is_boolean() {
                return Err(Failure::input("bodies must be boolean"));
            }
        } else if !schema["properties"]
            .get(key)
            .is_some_and(|rule| value_matches(value, rule))
        {
            return Err(Failure::input(format!(
                "{tool}: unknown or incorrectly typed field {key}"
            )));
        }
    }
    let required = |rule: &Value| {
        rule["required"]
            .as_array()
            .into_iter()
            .flatten()
            .all(|key| key.as_str().is_some_and(|key| args.contains_key(key)))
    };
    if !required(schema)
        || schema["oneOf"]
            .as_array()
            .is_some_and(|choices| choices.iter().filter(|choice| required(choice)).count() != 1)
    {
        return Err(Failure::input(format!(
            "{tool}: missing or mutually exclusive required fields"
        )));
    }
    if tool == "run_tests"
        && !["command", "commands", "suite"]
            .iter()
            .any(|key| args.contains_key(*key))
    {
        return Err(Failure::input("test requires command, commands or suite"));
    }
    if tool == "find_impacted_tests"
        && !args.contains_key("tx_id")
        && args
            .get("symbol_ids")
            .and_then(Value::as_array)
            .is_none_or(Vec::is_empty)
    {
        return Err(Failure::input(
            "impacted needs an open transaction or a non-empty target / targets",
        ));
    }
    Ok(())
}

/// Whether a commit/rebase failure payload carries symbol or container conflicts.
#[must_use]
pub fn has_conflicts(result: &Value) -> bool {
    ["conflicting_symbols", "conflicting_containers"]
        .iter()
        .any(|key| {
            result
                .get(key)
                .is_some_and(|value| value.as_array().is_none_or(|items| !items.is_empty()))
        })
}

/// Whether a commit refusal is pure orthogonal base drift that can safely auto-rebase.
#[must_use]
pub fn clean_base_drift(result: &Value) -> bool {
    (result["needs_rebase"] == true || result["code"] == "needs_rebase")
        && result["tx_alive"] != false
        && !has_conflicts(result)
}

fn check_reply(tool: &str, reply: ToolResponse) -> Result<Value, Failure> {
    let queued = matches!(reply.result["status"].as_str(), Some("queued" | "running"))
        && reply.result["job_id"].is_string();
    if !reply.ok || tool == "run_tests" && reply.result["passed"] != true && !queued {
        return Err(Failure::from_tool(tool, reply.result));
    }
    for key in ["symbols", "containers", "targets"] {
        if let Some(error) = reply.result[key]
            .as_array()
            .into_iter()
            .flatten()
            .find(|item| item.get("error").is_some())
        {
            return Err(Failure::from_tool(tool, error.clone()));
        }
    }
    Ok(reply.result)
}

/// Execute a pipeline with fresh session state.
#[must_use]
pub fn run(params: &Value, dispatch: impl FnMut(&str, Value) -> ToolResponse) -> ToolResponse {
    run_with_session(params, &mut SgpSessionState::default(), dispatch)
}

pub(crate) fn host_dispatch_required() -> ToolResponse {
    ToolResponse {
        ok: false,
        warnings: WarningDelivery::default(),
        result: json!({
            "error": {
                "code": "host_dispatch_required",
                "step_index": 0,
                "op": "pipeline",
                "reason": "this host does not provide authorized dispatch for SGP",
                "fix_hint": "Use this host's individual canonical MCP tools.",
                "valid_ops": Op::NAMES,
            },
            "tx_alive": false,
        }),
    }
}

/// Execute the pipeline with a host's canonical dispatcher for every operation, including
/// internal reads, transaction lifecycle, and cleanup. The callback must authorize each call
/// and enforce transaction ownership exactly as it does for a direct tool invocation.
#[must_use]
pub fn run_with_session(
    params: &Value,
    session: &mut SgpSessionState,
    dispatch: impl FnMut(&str, Value) -> ToolResponse,
) -> ToolResponse {
    run_pipeline(params, session, false, dispatch)
}

fn annotate_result(
    session: &mut SgpSessionState,
    result: &mut Value,
    ids: &mut BTreeSet<String>,
    paths: &mut BTreeSet<String>,
) {
    match result {
        Value::Object(fields) => {
            if let Some(id) = fields.get("symbol_id").and_then(Value::as_str) {
                ids.insert(id.to_owned());
                fields.insert("handle".into(), json!(session.insert_handle(id)));
            }
            if let Some(path) = fields.get("path").and_then(Value::as_str) {
                paths.insert(path.to_owned());
            }
            for value in fields.values_mut() {
                annotate_result(session, value, ids, paths);
            }
        }
        Value::Array(items) => {
            for value in items {
                annotate_result(session, value, ids, paths);
            }
        }
        _ => {}
    }
}

fn begin_pipeline_tx<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
) -> Result<(), Failure> {
    let mut begin = json!({ "ref": pipeline.active_ref });
    if let Some(intent) = &pipeline.tx.intent {
        begin["intent"] = json!(intent);
    }
    let reply = pipeline.invoke("begin_tx", begin);
    if !reply.ok {
        return Err(Failure::from_tool("begin_tx", reply.result));
    }
    pipeline.tx.tx_id = reply.result["tx_id"].as_u64();
    if pipeline.tx.tx_id.is_none() {
        return Err(Failure::from_tool("begin_tx", reply.result));
    }
    pipeline.active_siblings = reply.result.get("active_siblings").cloned();
    Ok(())
}

fn read_complete_outline<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    path: &str,
) -> Result<(Value, Vec<Value>), Failure> {
    let mut args = json!({ "path": path });
    if let Some(id) = pipeline.tx.tx_id {
        args["tx_id"] = json!(id);
    } else {
        args["ref"] = json!(pipeline.active_ref);
    }
    let mut container = check_reply("read_container", pipeline.invoke("read_container", args))?;
    let outline = container["outline"]
        .take()
        .as_array()
        .filter(|entries| {
            entries
                .iter()
                .all(|entry| entry["alive"] == false || entry["symbol_id"].is_string())
        })
        .ok_or_else(|| incomplete_outline(path))?
        .iter()
        .filter(|entry| entry["alive"] != false)
        .cloned()
        .collect();
    if container["truncated"] == true {
        return Err(incomplete_outline(path));
    }
    Ok((container, outline))
}

fn incomplete_outline(path: &str) -> Failure {
    let mut failure = Failure::new(
        "incomplete_target",
        format!("could not read a complete outline or symbol batch for {path}"),
        "Search by exact name and path, then retry using a symbol ID.",
    );
    failure.detail = Some(Box::new(json!({ "path": path })));
    failure
}

fn read_outline_symbols<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    path: &str,
    ids: &[&str],
) -> Result<BTreeMap<String, Value>, Failure> {
    if ids.is_empty() {
        return Ok(BTreeMap::new());
    }
    let mut args = json!({ "symbol_ids": ids });
    if let Some(id) = pipeline.tx.tx_id {
        args["tx_id"] = json!(id);
    } else {
        args["ref"] = json!(pipeline.active_ref);
    }
    let mut reply = check_reply("read_symbols", pipeline.invoke("read_symbols", args))?;
    if reply["truncated"] == true {
        return Err(incomplete_outline(path));
    }
    let rows = reply["symbols"]
        .as_array_mut()
        .ok_or_else(|| incomplete_outline(path))?;
    let mut symbols = BTreeMap::new();
    for row in rows {
        let symbol = row["symbol"].take();
        if let Some(id) = symbol["symbol_id"].as_str()
            && symbol["alive"] != false
        {
            symbols.insert(id.to_owned(), symbol);
        }
    }
    if ids.iter().any(|id| !symbols.contains_key(*id)) {
        return Err(incomplete_outline(path));
    }
    Ok(symbols)
}

fn copy_parent_ids(outline: &mut [Value], symbols: &BTreeMap<String, Value>) {
    for entry in outline {
        if !entry["parent_id"].is_string()
            && let Some(id) = entry["symbol_id"].as_str()
            && let Some(parent) = symbols.get(id).and_then(|symbol| symbol.get("parent_id"))
        {
            entry["parent_id"] = parent.clone();
        }
    }
}

fn hydrate_selector_parents<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    path: &str,
    outline: &mut [Value],
    names: &BTreeSet<String>,
) -> Result<(), Failure> {
    // Canonical container outlines omit parent_id. Batch the matching names so
    // a qualifier can resolve the parent from the same outline.
    let ids: Vec<_> = outline
        .iter()
        .filter(|entry| {
            !entry["parent_id"].is_string()
                && entry["name"]
                    .as_str()
                    .is_some_and(|name| names.contains(name))
        })
        .filter_map(|entry| entry["symbol_id"].as_str())
        .collect();
    let symbols = read_outline_symbols(pipeline, path, &ids)?;
    copy_parent_ids(outline, &symbols);
    Ok(())
}

fn resolve_outline_selector<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    path: &str,
    selector: &str,
) -> Result<String, Failure> {
    let (qualifier, name) = selector
        .rsplit_once("::")
        .map_or((None, selector), |(qualifier, name)| {
            (Some(qualifier), name)
        });
    let (_, mut outline) = read_complete_outline(pipeline, path)?;
    let exact_count = outline.iter().filter(|entry| entry["name"] == name).count();
    if qualifier.is_some() || exact_count > 1 {
        hydrate_selector_parents(
            pipeline,
            path,
            &mut outline,
            &BTreeSet::from([name.to_owned()]),
        )?;
    }
    let matches: Vec<_> = outline
        .iter()
        .filter(|entry| selector_matches(entry, &outline, qualifier, name))
        .collect();
    match matches.as_slice() {
        [entry] => entry["symbol_id"]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| incomplete_outline(path)),
        [] => {
            let names = fuzzy_outline_matches(&outline, name)
                .iter()
                .filter_map(|entry| entry["name"].as_str().map(str::to_owned))
                .collect();
            hydrate_selector_parents(pipeline, path, &mut outline, &names)?;
            let suggestions = fuzzy_outline_matches(&outline, name)
                .into_iter()
                .map(|entry| candidate_detail(pipeline.session, path, entry, &outline))
                .collect::<Vec<_>>();
            let mut failure = Failure::new(
                "target_not_found",
                format!("no symbol matches {path}::{selector}"),
                "Try a suggested handle or selector, or check the container path and symbol name.",
            );
            failure.detail = Some(Box::new(
                json!({ "path": path, "suggestions": suggestions }),
            ));
            Err(failure)
        }
        _ => Err(ambiguous_candidates(
            pipeline.session,
            path,
            &outline,
            matches,
            Failure::new(
                "ambiguous_target",
                format!("multiple symbols match {path}::{selector}"),
                "Retry using a candidate's handle, selector, or symbol ID.",
            ),
        )),
    }
}

fn selector_matches(entry: &Value, outline: &[Value], qualifier: Option<&str>, name: &str) -> bool {
    if entry["name"] != name {
        return false;
    }
    let Some(qualifier) = qualifier else {
        return true;
    };
    entry["kind"] == qualifier
        || entry["namespace"].as_str().is_some_and(|namespace| {
            namespace == qualifier
                || namespace.strip_suffix(qualifier).is_some_and(|prefix| {
                    prefix.ends_with("::") || prefix.ends_with(" > ") || prefix.ends_with('.')
                })
        })
        || parent_names(entry, outline)
            .is_some_and(|(parent, qualified)| parent == qualifier || qualified == qualifier)
}

fn parent_names<'a>(entry: &Value, outline: &'a [Value]) -> Option<(&'a str, String)> {
    let parent_id = entry["parent_id"].as_str()?;
    let parent = outline
        .iter()
        .find(|candidate| candidate["symbol_id"] == parent_id)?;
    let name = parent["name"].as_str()?;
    // The Rust adapter names impl containers impl_Type or impl_Trait_for_Type.
    let name = if parent["kind"] == "impl" {
        let name = name.strip_prefix("impl_").unwrap_or(name);
        let name = name.split_once('#').map_or(name, |(name, _)| name);
        name.rsplit_once("_for_").map_or(name, |(_, name)| name)
    } else {
        name
    };
    let namespace = parent["namespace"].as_str().unwrap_or_default();
    Some((name, format!("{namespace}::{name}")))
}

fn candidate_detail(
    session: &mut SgpSessionState,
    path: &str,
    entry: &Value,
    outline: &[Value],
) -> Value {
    let mut detail = entry.clone();
    let id = entry["symbol_id"].as_str().unwrap_or_default();
    let name = entry["name"].as_str().unwrap_or_default();
    let parent = parent_names(entry, outline);
    let qualifiers = [
        parent.as_ref().map(|(name, _)| *name),
        parent.as_ref().map(|(_, name)| name.as_str()),
        entry["namespace"].as_str(),
        entry["kind"].as_str(),
    ];
    let selector = qualifiers
        .into_iter()
        .flatten()
        .map(Some)
        .chain([None])
        .filter(|qualifier| qualifier.is_none_or(|value| !value.is_empty()))
        .find(|qualifier| {
            outline
                .iter()
                .filter(|other| selector_matches(other, outline, *qualifier, name))
                .count()
                == 1
        })
        .map_or_else(
            || id.to_owned(),
            |qualifier| {
                qualifier.map_or_else(
                    || format!("{path}::{name}"),
                    |qualifier| format!("{path}::{qualifier}::{name}"),
                )
            },
        );
    detail["handle"] = json!(session.insert_handle(id));
    detail["selector"] = json!(selector);
    detail
}

fn outline_order(first: &Value, second: &Value) -> std::cmp::Ordering {
    ["name", "namespace", "kind", "symbol_id"]
        .into_iter()
        .map(|field| first[field].as_str().cmp(&second[field].as_str()))
        .find(|order| !order.is_eq())
        .unwrap_or(std::cmp::Ordering::Equal)
}

fn ambiguous_candidates(
    session: &mut SgpSessionState,
    path: &str,
    outline: &[Value],
    mut matches: Vec<&Value>,
    mut failure: Failure,
) -> Failure {
    let total = matches.len();
    matches.sort_unstable_by(|first, second| outline_order(first, second));
    let candidates: Vec<_> = matches
        .into_iter()
        .take(3)
        .map(|entry| candidate_detail(session, path, entry, outline))
        .collect();
    failure.detail = Some(Box::new(json!({
        "path": path,
        "total_candidates": total,
        "candidates": candidates,
    })));
    failure
}

fn fuzzy_outline_matches<'a>(outline: &'a [Value], name: &str) -> Vec<&'a Value> {
    let name = name.to_lowercase();
    let limit = (name.chars().count() / 3).max(2);
    let mut matches: Vec<_> = outline
        .iter()
        .filter_map(|entry| {
            let candidate = entry["name"].as_str()?.to_lowercase();
            let rank = if candidate == name {
                (0, 0)
            } else if candidate.starts_with(&name) {
                (1, candidate.len())
            } else if candidate.contains(&name) {
                (2, candidate.len())
            } else {
                let distance = edit_distance(&name, &candidate, limit)?;
                (3, distance)
            };
            Some((rank, entry))
        })
        .collect();
    matches.sort_unstable_by(|(first_rank, first), (second_rank, second)| {
        first_rank
            .cmp(second_rank)
            .then_with(|| outline_order(first, second))
    });
    matches
        .into_iter()
        .take(3)
        .map(|(_, entry)| entry)
        .collect()
}

fn edit_distance(query: &str, candidate: &str, limit: usize) -> Option<usize> {
    let candidate: Vec<_> = candidate.chars().collect();
    if query.chars().count().abs_diff(candidate.len()) > limit {
        return None;
    }
    let mut costs: Vec<_> = (0..=candidate.len()).collect();
    for (row, query_char) in query.chars().enumerate() {
        let mut diagonal = costs[0];
        costs[0] = row + 1;
        for (column, candidate_char) in candidate.iter().enumerate() {
            let previous = costs[column + 1];
            costs[column + 1] = (diagonal + usize::from(query_char != *candidate_char))
                .min(previous.min(costs[column]) + 1);
            diagonal = previous;
        }
        if costs.iter().all(|cost| *cost > limit) {
            return None;
        }
    }
    costs.last().copied().filter(|distance| *distance <= limit)
}

fn prepare_file_edit<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    args: &Map<String, Value>,
) -> Result<(&'static str, Value), Failure> {
    let required_string = |field: &str| {
        args.get(field)
            .and_then(Value::as_str)
            .ok_or_else(|| Failure::input(format!("file edit requires a string {field}")))
    };
    if args.contains_key("body") {
        return Err(Failure::new(
            "invalid_arguments",
            "file edit requires old and new instead of body",
            "Use edit(path, old, new) for a targeted replacement or write_file for a whole-file write.",
        ));
    }
    if let Some(field) = args
        .keys()
        .find(|field| !matches!(field.as_str(), "path" | "old" | "new" | "include_refs"))
    {
        return Err(Failure::input(format!("file edit: unknown field {field}")));
    }
    let path = required_string("path")?;
    let old = required_string("old")?;
    let new = required_string("new")?;
    if old.is_empty() {
        return Err(Failure::input("file edit requires non-empty old text"));
    }
    let include_refs = args.get("include_refs");
    if include_refs.is_some_and(|value| !value.is_boolean()) {
        return Err(Failure::input("include_refs must be boolean"));
    }
    let tx_id = pipeline
        .tx
        .tx_id
        .ok_or_else(|| Failure::input("file edit requires an open transaction"))?;
    let (container, mut outline) = read_complete_outline(pipeline, path)?;
    let ids: Vec<_> = outline
        .iter()
        .filter_map(|entry| entry["symbol_id"].as_str())
        .collect();
    let symbols = read_outline_symbols(pipeline, path, &ids)?;
    if symbols.values().any(|symbol| !symbol["body"].is_string()) {
        return Err(incomplete_outline(path));
    }
    copy_parent_ids(&mut outline, &symbols);
    let matches: Vec<_> = outline
        .iter()
        .filter(|entry| {
            entry["symbol_id"]
                .as_str()
                .and_then(|id| symbols.get(id))
                .and_then(|symbol| symbol["body"].as_str())
                .is_some_and(|body| body.contains(old))
        })
        .collect();
    match matches.as_slice() {
        [entry] => {
            let mut params = json!({
                "tx_id": tx_id, "symbol_id": entry["symbol_id"], "old": old, "new": new,
            });
            if let Some(include_refs) = include_refs {
                params["include_refs"] = include_refs.clone();
            }
            Ok(("replace_in_symbol", params))
        }
        [] => {
            if let Some(params) = import_replacement(&container, path, tx_id, old, new) {
                return Ok(("update_container_imports", params));
            }
            let symbols: Vec<_> = outline
                .iter()
                .take(3)
                .map(|entry| candidate_detail(pipeline.session, path, entry, &outline))
                .collect();
            let mut failure = Failure::new(
                "edit_target_not_found",
                format!(
                    "old text does not match a single symbol or a unique import slice in {path}"
                ),
                "Check whitespace and split edits that span more than one symbol. Re-read the file to find exact text.",
            );
            failure.detail = Some(Box::new(json!({
                "path": path, "total_symbols": outline.len(), "symbols": symbols,
            })));
            Err(failure)
        }
        _ => Err(ambiguous_candidates(
            pipeline.session,
            path,
            &outline,
            matches,
            Failure::new(
                "ambiguous_edit_target",
                format!("old text matches multiple symbols in {path}"),
                "Use a candidate's handle or selector as target, or include more surrounding text.",
            ),
        )),
    }
}

fn import_replacement(
    container: &Value,
    path: &str,
    tx_id: u64,
    old: &str,
    new: &str,
) -> Option<Value> {
    let imports: Vec<_> = container
        .get("imports")
        .or_else(|| container.get("external_imports"))?
        .as_array()?
        .iter()
        .map(Value::as_str)
        .collect::<Option<_>>()?;
    let remove: Vec<_> = old.lines().collect();
    let add: Vec<_> = new.lines().collect();
    let mut matches = imports
        .windows(remove.len())
        .enumerate()
        .filter(|(_, lines)| *lines == remove);
    let start = matches.next()?.0;
    if matches.next().is_some() {
        return None;
    }

    let mut replaced = imports.clone();
    replaced.splice(start..start + remove.len(), add.iter().copied());

    // The canonical delta removes every trim-equivalent line and appends additions.
    // Use its full header form when the delta would change ordering or duplicates.
    let mut delta = imports;
    delta.retain(|line| !remove.iter().any(|removed| line.trim() == removed.trim()));
    for &line in &add {
        if !delta.iter().any(|current| current.trim() == line.trim()) {
            delta.push(line);
        }
    }
    if delta == replaced {
        Some(json!({ "tx_id": tx_id, "path": path, "remove": remove, "add": add }))
    } else {
        Some(json!({
            "tx_id": tx_id, "path": path, "external_imports": replaced,
            "confirm_clear": replaced.is_empty(),
        }))
    }
}

fn normalize_test_cmd(args: &mut Map<String, Value>) -> Result<(), Failure> {
    let Some(cmd) = args.remove("cmd") else {
        return Ok(());
    };
    let invalid_cmd = |reason| {
        Failure::new(
            "invalid_arguments",
            reason,
            "Use cmd for one executable, or use commands: [[\"program\", \"arg\"], [\"program2\"]].",
        )
    };
    if ["command", "args", "commands", "suite"]
        .iter()
        .any(|field| args.contains_key(*field))
    {
        return Err(invalid_cmd(
            "cmd cannot be combined with command, args, commands or suite",
        ));
    }
    let cmd = cmd
        .as_str()
        .ok_or_else(|| invalid_cmd("cmd must be a string"))?;
    let words = split_test_cmd(cmd).map_err(invalid_cmd)?;
    let Some((command, arguments)) = words.split_first() else {
        return Err(invalid_cmd("cmd must name an executable"));
    };
    if command.is_empty()
        || command.contains('\0')
        || arguments.iter().any(|arg| arg.contains('\0'))
    {
        return Err(invalid_cmd(
            "cmd has an empty executable or a NUL character",
        ));
    }
    args.insert("command".into(), json!(command));
    args.insert("args".into(), json!(arguments));
    Ok(())
}

fn split_test_cmd(cmd: &str) -> Result<Vec<String>, &'static str> {
    let mut input = cmd.chars().peekable();
    let mut argv = Vec::new();
    let mut word = None::<String>;
    let mut quote = None;
    while let Some(character) = input.next() {
        match (quote, character) {
            (Some(open), close) if open == close => quote = None,
            (None, '\'' | '"') => {
                quote = Some(character);
                word.get_or_insert_with(String::new);
            }
            (None | Some('"'), '\\') => {
                let escaped = input.next().ok_or("cmd ends with an unpaired backslash")?;
                if escaped != '\n' {
                    let word = word.get_or_insert_with(String::new);
                    if quote == Some('"') && !matches!(escaped, '$' | '"' | '\\' | '`') {
                        word.push('\\');
                    }
                    word.push(escaped);
                }
            }
            (None, '\n' | '\r' | '|' | ';' | '&' | '>' | '<' | '`') => {
                return Err("cmd contains an unquoted shell operator");
            }
            (None, '$') if input.peek() == Some(&'(') => {
                return Err("cmd contains an unquoted command substitution");
            }
            (None, ' ' | '\t') => {
                if let Some(word) = word.take() {
                    argv.push(word);
                }
            }
            _ => word.get_or_insert_with(String::new).push(character),
        }
    }
    if quote.is_some() {
        return Err("cmd contains an unterminated quote");
    }
    argv.extend(word);
    Ok(argv)
}

#[cfg(test)]
mod tests {
    use super::{run, run_with_session};
    use crate::sgp_session::SgpSessionState;
    use crate::{McpServer, ToolProfile, ToolRequest, ToolResponse};
    use sace_adapter_text::TextAdapter;
    use sace_engine::{MemoryStore, WarningDelivery};
    use sace_model::{Container, Contract, DependencyEdge, EdgeKind, Snapshot, SymbolVersion};
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};

    fn fixture(ambiguous: bool) -> (McpServer, MemoryStore) {
        let fixture_symbol = |id: &str, ctr: &str, name: &str, namespace: &str, refs| {
            let mut symbol = SymbolVersion {
                symbol_id: id.into(),
                alive: true,
                language: "text".into(),
                kind: "document".into(),
                display_name: name.into(),
                namespace: namespace.into(),
                container_id: ctr.into(),
                parent_id: None,
                visibility: "public".into(),
                body: format!("initial {name}\n"),
                doc: String::new(),
                contract: Contract::new("text", "text: document"),
                refs,
                order_rank: 0,
                body_hash: String::new(),
                version_hash: String::new(),
                body_commit: String::new(),
                meta_commit: String::new(),
                last_commit: String::new(),
                sym_ver: 0,
                source_line: None,
            };
            symbol.rehash();
            symbol
        };
        let mut target = Container::new("ctr_target", "text", "file", "target.txt", false);
        target.members.push("sym_target".into());
        let mut other = Container::new("ctr_caller", "text", "file", "caller.txt", false);
        other.members.push("sym_caller".into());
        other.rehash();
        let mut symbols = BTreeMap::from([
            (
                "sym_target".into(),
                fixture_symbol("sym_target", "ctr_target", "down", "value", BTreeSet::new()),
            ),
            (
                "sym_caller".into(),
                fixture_symbol(
                    "sym_caller",
                    "ctr_caller",
                    "up",
                    "value",
                    BTreeSet::from([DependencyEdge {
                        to: "sym_target".into(),
                        kind: EdgeKind::Calls,
                    }]),
                ),
            ),
        ]);
        if ambiguous {
            target.members.push("sym_type".into());
            symbols.insert(
                "sym_type".into(),
                fixture_symbol("sym_type", "ctr_target", "down", "type", BTreeSet::new()),
            );
        }
        target.rehash();
        let snapshot = Snapshot::from_maps(
            symbols,
            BTreeMap::from([("ctr_target".into(), target), ("ctr_caller".into(), other)]),
        );
        let (store, _) = MemoryStore::init_with_root(snapshot, "main");
        (
            McpServer::new(2, 10).with_tool_profile(ToolProfile::Sgp),
            store,
        )
    }

    fn call(
        server: &mut McpServer,
        store: &mut MemoryStore,
        tool: &str,
        params: Value,
    ) -> ToolResponse {
        server.handle(
            store,
            &TextAdapter::new(),
            &ToolRequest {
                session_id: "sgp-test".into(),
                tool: tool.into(),
                params,
            },
        )
    }

    fn successful(reply: ToolResponse) -> Value {
        assert!(reply.ok, "{}", reply.result);
        reply.result
    }

    #[test]
    fn advertises_one_tool_in_under_two_kilobytes() {
        let (mut server, mut store) = fixture(false);
        let response = server
            .handle_jsonrpc(
                &mut store,
                &TextAdapter::new(),
                "sgp-test",
                &json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}),
            )
            .expect("tools/list reply");
        let list = &response["result"];
        assert_eq!(list["tools"].as_array().expect("tools").len(), 1);
        assert_eq!(list["tools"][0]["name"], "sgp");
        assert!(list.to_string().len() < 2_000);
    }

    #[test]
    fn head_and_branch_operations_reuse_canonical_results() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [
                    {"op": "head"},
                    {"op": "branch", "action": "create", "name": "feature", "from_ref": "main"},
                    {"op": "branch", "action": "list"},
                ],
            }),
        ));
        let head = &result["steps"][0]["result"]["commit_id"];
        assert!(head.is_string());
        assert_eq!(&result["steps"][1]["result"]["commit_id"], head);
        assert_eq!(
            result["steps"][2]["result"]["branches"][0]["name"],
            "feature"
        );
        assert_eq!(result["tx_alive"], false);
    }

    #[test]
    fn callers_feed_a_following_read_and_emit_handles() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [
                    {"id": "hits", "op": "callers", "target": "target.txt::down"},
                    {"op": "read", "targets": "$hits.symbol_ids"},
                    {"op": "read", "target": "@s1", "bodies": false}
                ],
            }),
        ));
        let first = &result["steps"][0]["result"];
        assert_eq!(first["symbol_ids"], json!(["sym_caller"]));
        assert_eq!(first["callers"][0]["handle"], "@s1");
        let second = &result["steps"][1]["result"]["symbols"][0]["symbol"];
        assert_eq!(second["symbol_id"], "sym_caller");
        assert_eq!(second["body"], "initial up\n");
        assert!(
            result["steps"][2]["result"]["symbols"][0]["symbol"]
                .get("body")
                .is_none()
        );
    }

    #[test]
    fn bad_operation_and_ambiguous_targets_have_recovery_details() {
        let (mut server, mut store) = fixture(true);
        let reply = call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [{"op": "invent"}]}),
        );
        assert!(!reply.ok);
        assert_eq!(reply.result["error"]["code"], "invalid_op");
        assert_eq!(reply.result["error"]["step_index"], 0);
        assert!(reply.result["error"]["fix_hint"].is_string());
        assert_eq!(reply.result["error"]["valid_ops"][0], "list");

        let reply = call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [{"op": "read", "target": "target.txt::down"}],
            }),
        );
        assert!(!reply.ok);
        assert_eq!(reply.result["error"]["code"], "ambiguous_target");
        let candidates = &reply.result["error"]["detail"]["candidates"];
        assert_eq!(candidates.as_array().expect("candidates").len(), 2);
        assert_eq!(candidates[0]["handle"], "@s1");
        assert!(candidates[1]["symbol_id"].is_string());
    }

    #[test]
    fn edit_and_multiple_tests_land_together() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [
                    {"op": "edit", "target": "target.txt::down", "old": "initial", "new": "updated"},
                    {"op": "test", "commands": [
                        ["cargo", "--version"],
                        ["cargo", "--version"]
                    ]},
                    {"op": "commit", "message": "Update target"}
                ]
            }),
        ));
        assert_eq!(
            result["steps"][1]["result"]["commands"]
                .as_array()
                .expect("commands")
                .len(),
            2
        );
        assert!(result["steps"][2]["result"]["commit_id"].is_string());
        assert_eq!(result["tx_alive"], false);
        let read = successful(call(
            &mut server,
            &mut store,
            "read_symbol",
            json!({"symbol_id": "sym_target"}),
        ));
        assert_eq!(read["symbol"]["body"], "updated down\n");
    }

    #[test]
    fn failures_abort_or_keep_the_transaction_as_requested() {
        for keep in [false, true] {
            let (mut server, mut store) = fixture(false);
            let reply = call(
                &mut server,
                &mut store,
                "sgp",
                json!({
                    "tx": {"keep_tx_on_error": keep},
                    "steps": [
                        {"op": "edit", "target": "sym_target", "body": "staged\n"},
                        {"op": "test", "command": "cargo", "args": ["--invalid-sgp-test-option"]},
                        {"op": "commit"}
                    ]
                }),
            );
            assert!(!reply.ok);
            assert_eq!(
                reply.result["error"]["code"], "test_failed",
                "{}",
                reply.result
            );
            assert_eq!(reply.result["tx_alive"], keep);
            assert_eq!(server.commit_engine.active_tx_count(), usize::from(keep));
            if keep {
                let id = reply.result["tx_id"]
                    .as_u64()
                    .expect("retained transaction");
                let read = successful(call(
                    &mut server,
                    &mut store,
                    "read_symbol",
                    json!({
                        "symbol_id": "sym_target", "tx_id": id,
                    }),
                ));
                assert_eq!(read["symbol"]["body"], "staged\n");
            }
        }
    }

    #[test]
    fn rebase_retries_after_a_real_orthogonal_commit() {
        let (mut server, mut store) = fixture(false);
        let mut rebases = 0;
        let mut advanced = false;
        let reply = run(
            &json!({
                "steps": [
                    {"op": "edit", "target": "sym_target", "body": "ours\n"},
                    {"op": "test", "command": "cargo", "args": ["--version"]},
                    {"op": "commit"}
                ],
            }),
            |tool, args| {
                // The standalone commit engine retries clean drift internally. Inject the HTTP
                // dispatcher's retry receipt after landing an actual independent edit through MCP.
                if tool == "commit" && !advanced {
                    advanced = true;
                    let parallel = successful(call(&mut server, &mut store, "begin_tx", json!({})));
                    let tx = &parallel["tx_id"];
                    successful(call(
                        &mut server,
                        &mut store,
                        "write_symbol",
                        json!({
                            "tx_id": tx, "symbol_id": "sym_caller", "body": "theirs\n",
                        }),
                    ));
                    successful(call(
                        &mut server,
                        &mut store,
                        "commit",
                        json!({"tx_id": tx}),
                    ));
                    return ToolResponse {
                        ok: false,
                        warnings: WarningDelivery::default(),
                        result: json!({
                            "tx_alive": true, "needs_rebase": true,
                            "conflicting_symbols": [], "conflicting_containers": [],
                        }),
                    };
                }
                if tool == "rebase_tx" {
                    rebases += 1;
                }
                call(&mut server, &mut store, tool, args)
            },
        );
        successful(reply);
        assert_eq!(rebases, 1);
        let read = successful(call(
            &mut server,
            &mut store,
            "read_symbols",
            json!({
                "symbol_ids": ["sym_target", "sym_caller"],
            }),
        ));
        assert_eq!(read["symbols"][0]["symbol"]["body"], "ours\n");
        assert_eq!(read["symbols"][1]["symbol"]["body"], "theirs\n");
    }

    #[test]
    fn file_scope_and_path_prefix_aliases_keep_reads_focused() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [
                    {"op": "read", "scope": "file", "target": "target.txt", "bodies": true},
                    {"op": "search", "query": "down", "prefix": "target"},
                    {"op": "grep", "pattern": "initial", "prefix": "target"}
                ],
            }),
        ));
        assert_eq!(
            result["steps"][0]["result"]["files"]["target.txt"],
            "initial down\n"
        );
        assert_eq!(
            result["steps"][1]["result"]["symbol_ids"],
            json!(["sym_target"])
        );
        assert_eq!(
            result["steps"][2]["result"]["symbol_ids"],
            json!(["sym_target"])
        );
    }

    #[test]
    fn normalize_test_shorthands_without_interpreting_shell_syntax() {
        let mut compound = json!({
            "commands": ["cargo test -p fixture", ["node", "build.mjs"]],
        });
        assert!(super::normalize_test_args(compound.as_object_mut().expect("args")).is_ok());
        assert_eq!(
            compound["commands"],
            json!([["cargo", "test", "-p", "fixture"], ["node", "build.mjs"]])
        );
        for command in [
            json!("cargo test -p fixture"),
            json!(["cargo", "test", "-p", "fixture"]),
        ] {
            let mut single = json!({"command": command});
            assert!(super::normalize_test_args(single.as_object_mut().expect("args")).is_ok());
            assert_eq!(
                single,
                json!({"command": "cargo", "args": ["test", "-p", "fixture"]})
            );
        }

        let mut literal =
            json!({"command": "/a folder/test program", "args": ["literal argument"]});
        let before = literal.clone();
        assert!(super::normalize_test_args(literal.as_object_mut().expect("args")).is_ok());
        assert_eq!(literal, before);

        let mut named = json!({"suite": "cargo test -p suite name"});
        let before = named.clone();
        assert!(super::normalize_test_args(named.as_object_mut().expect("args")).is_ok());
        assert_eq!(named, before);

        let mut with_shell = json!({"commands": ["cargo test && touch marker"]});
        let result = super::normalize_test_args(with_shell.as_object_mut().expect("args"));
        assert!(result.is_err());
    }

    #[test]
    fn list_limit_truncates_paths_before_handle_annotation() {
        let mut args = json!({"limit": 1, "paths_only": true});
        let Ok(limit) =
            super::take_list_limit(super::Op::List, args.as_object_mut().expect("args"))
        else {
            panic!("valid limit");
        };
        assert_eq!(args, json!({"paths_only": true}));
        let mut result = json!({"containers": ["alpha.rs", "beta.rs"]});
        super::limit_list_reply(&mut result, limit);
        assert_eq!(
            result,
            json!({"containers": ["alpha.rs"], "truncated": true})
        );
    }

    #[test]
    fn static_layout_preflight_checks_duplicate_ids_and_terminal_ops() {
        for (steps, expected_index) in [
            (
                json!([{"op": "head", "id": "once"}, {"op": "head", "id": "once"}]),
                1,
            ),
            (json!([{"op": "commit"}, {"op": "head"}]), 0),
            (json!([{"op": "abort"}, {"op": "head"}]), 0),
        ] {
            let result = super::preflight_step_layout(steps.as_array().expect("steps"));
            let Err((index, _, failure)) = result else {
                panic!("invalid layout");
            };
            assert_eq!(index, expected_index);
            assert_eq!(failure.code, "invalid_arguments");
        }
    }

    #[test]
    fn container_create_with_body_explains_the_two_steps() {
        let (mut server, mut store) = fixture(false);
        let reply = call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [
                    {"op": "create", "scope": "container", "path": "new.rs", "body": "fn first() {}"}
                ],
            }),
        );
        assert!(!reply.ok);
        assert_eq!(reply.result["error"]["code"], "invalid_arguments");
        assert!(
            reply.result["error"]["fix_hint"]
                .as_str()
                .expect("actionable hint")
                .contains("one symbol per declaration")
        );
        assert_eq!(server.commit_engine.active_tx_count(), 0);
    }

    #[test]
    fn hosted_raw_dispatch_cannot_run_nested_operations() {
        let (_, mut store) = fixture(false);
        let mut server = McpServer::with_limits(2, 10, 16, 64);
        let reply = call(
            &mut server,
            &mut store,
            "sgp",
            json!({
                "steps": [{"op": "edit", "target": "sym_target", "body": "blocked\n"}],
            }),
        );
        assert!(!reply.ok);
        assert_eq!(reply.result["error"]["code"], "host_dispatch_required");
        assert_eq!(server.commit_engine.active_tx_count(), 0);
    }

    #[test]
    fn session_reuses_handles_and_branch_selection_across_calls() {
        let (mut server, mut store) = fixture(false);
        let mut session = SgpSessionState::with_capacity(1);
        let mut request = |params| {
            run_with_session(&params, &mut session, |tool, args| {
                call(&mut server, &mut store, tool, args)
            })
        };
        let result = successful(request(json!({"steps": [
            {"op": "branch", "action": "create", "name": "feature", "from_ref": "main"},
            {"op": "head"},
            {"op": "edit", "target": "sym_target", "body": "feature body\n"},
            {"op": "commit"},
        ]})));
        assert_eq!(result["steps"][1]["result"]["ref"], "feature");
        let result = successful(request(json!({"steps": [
            {"op": "read", "target": "sym_target"},
        ]})));
        assert_eq!(
            result["steps"][0]["result"]["symbols"][0]["symbol"]["body"],
            "feature body\n"
        );
        assert_eq!(
            result["steps"][0]["result"]["symbols"][0]["symbol"]["handle"],
            "@s1"
        );
        let result = successful(request(json!({"steps": [{"op": "read", "target": "@s1"}]})));
        assert_eq!(
            result["steps"][0]["result"]["symbol_ids"],
            json!(["sym_target"])
        );

        let result = successful(request(json!({"tx": {"ref": "main"}, "steps": [
            {"op": "read", "target": "sym_caller"},
        ]})));
        assert_eq!(
            result["steps"][0]["result"]["symbols"][0]["symbol"]["handle"],
            "@s2"
        );
        let reply = request(json!({"steps": [{"op": "read", "target": "@s1"}]}));
        assert_eq!(reply.result["error"]["code"], "stale_handle");
        assert!(
            reply.result["error"]["fix_hint"]
                .as_str()
                .expect("hint")
                .contains("re-read")
        );
        let result = successful(request(json!({"steps": [{"op": "head"}]})));
        assert_eq!(result["steps"][0]["result"]["ref"], "main");
    }

    #[test]
    fn file_edit_changes_one_symbol_and_reports_a_miss() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "edit", "path": "target.txt", "old": "initial down", "new": "staged down"},
                {"op": "edit", "path": "target.txt", "old": "staged down", "new": "final down"},
                {"op": "diff"},
                {"op": "commit"},
            ]}),
        ));
        let first = &result["steps"][0]["result"];
        assert_eq!(first["routed_symbol_id"], "sym_target");
        assert_eq!(first["handle"], "@s1");
        assert_eq!(result["steps"][1]["result"]["handle"], "@s1");
        let diff = result["steps"][2]["result"]["symbols"]
            .as_array()
            .expect("changed symbols");
        assert_eq!(diff.len(), 1);
        assert_eq!(diff[0]["symbol_id"], "sym_target");

        let reply = call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "edit", "path": "target.txt", "old": "missing", "new": "replacement"},
            ]}),
        );
        assert!(!reply.ok);
        assert_eq!(reply.result["error"]["code"], "edit_target_not_found");
        assert_eq!(
            reply.result["error"]["detail"]["symbols"][0]["selector"],
            "target.txt::value::down"
        );
        assert_eq!(reply.result["tx_alive"], false);
    }

    fn mock_reply(result: Value) -> ToolResponse {
        ToolResponse {
            ok: true,
            warnings: WarningDelivery::default(),
            result,
        }
    }

    #[test]
    fn file_edit_reports_three_candidates_and_rejects_incomplete_reads() {
        let outline: Vec<_> = (0..4)
            .rev()
            .map(|index| {
                json!({
                    "symbol_id": format!("id{index}"), "name": format!("fn{index}"),
                    "namespace": "value", "kind": "function",
                })
            })
            .collect();
        for truncated in [false, true] {
            let reply = run(
                &json!({"steps": [
                    {"op": "edit", "path": "file.rs", "old": "old", "new": "new"},
                ]}),
                |tool, params| match tool {
                    "begin_tx" => mock_reply(json!({"tx_id": 7})),
                    "read_container" => {
                        assert_eq!(params["tx_id"], 7);
                        mock_reply(json!({"outline": outline, "truncated": truncated}))
                    }
                    "read_symbols" if !truncated => {
                        assert_eq!(params["tx_id"], 7);
                        mock_reply(json!({"symbols": outline.iter().map(|entry| json!({
                        "symbol": {"symbol_id": entry["symbol_id"], "body": "old", "alive": true},
                    })).collect::<Vec<_>>()}))
                    }
                    "abort" => mock_reply(json!({})),
                    other => panic!("unexpected {other}"),
                },
            );
            assert!(!reply.ok);
            if truncated {
                assert_eq!(reply.result["error"]["code"], "incomplete_target");
            } else {
                let error = &reply.result["error"];
                assert_eq!(error["code"], "ambiguous_edit_target");
                assert_eq!(error["detail"]["total_candidates"], 4);
                let candidates = error["detail"]["candidates"]
                    .as_array()
                    .expect("candidates");
                assert_eq!(candidates.len(), 3);
                assert_eq!(candidates[0]["symbol_id"], "id0");
                assert_eq!(candidates[0]["selector"], "file.rs::value::fn0");
                assert_eq!(candidates[2]["handle"], "@s3");
            }
        }
    }

    #[test]
    fn import_edits_preserve_header_order_and_ignore_nonunique_slices() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "imports", "target": "target.txt", "add": ["use first;", "use second;", "use third;"]},
                {"op": "edit", "path": "target.txt", "old": "use third;\n", "new": "use tail;\n"},
                {"op": "edit", "path": "target.txt", "old": "use first;\nuse second;", "new": "use head;"},
                {"op": "commit"},
            ]}),
        ));
        assert_eq!(
            result["steps"][1]["result"]["external_imports"],
            json!(["use first;", "use second;", "use tail;"])
        );
        assert_eq!(
            result["steps"][2]["result"]["external_imports"],
            json!(["use head;", "use tail;"])
        );
        assert!(
            super::import_replacement(
                &json!({"imports": ["same", "same"]}),
                "target.txt",
                7,
                "same",
                "different",
            )
            .is_none()
        );
    }

    #[test]
    fn qualified_selectors_resolve_namespace_and_parent_and_suggest_typos() {
        let (mut server, mut store) = fixture(true);
        let good = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "read", "target": "target.txt::type::down"},
            ]}),
        ));
        assert_eq!(
            good["steps"][0]["result"]["symbol_ids"],
            json!(["sym_type"])
        );

        let outline = json!([
            {"symbol_id":"p1","kind":"impl","namespace":"impl","name":"impl_Parent"},
            {"symbol_id":"p2","kind":"class","namespace":"Outer","name":"Other"},
            {"symbol_id":"m1","kind":"function","namespace":"value","name":"method"},
            {"symbol_id":"m2","kind":"function","namespace":"value","name":"method"},
            {"symbol_id":"m3","kind":"function","namespace":"inner","name":"methods"},
            {"symbol_id":"m4","kind":"function","namespace":"inner","name":"method_extra"},
        ]);
        let mock = |tool: &str, params: Value| match tool {
            "read_container" => mock_reply(json!({"outline": outline})),
            "read_symbols" => mock_reply(json!({"symbols": params["symbol_ids"]
                .as_array().expect("IDs").iter().map(|id| {
                    let parent = match id.as_str() {
                        Some("m1") => Some("p1"),
                        Some("m2") => Some("p2"),
                        _ => None,
                    };
                    json!({"symbol": {"symbol_id": id, "parent_id": parent}})
                }).collect::<Vec<_>>()})),
            other => panic!("unexpected {other}"),
        };
        let good = successful(run(
            &json!({"steps": [
                {"op": "read", "targets": ["file::Parent::method", "file::Outer::Other::method"]},
            ]}),
            mock,
        ));
        assert_eq!(
            good["steps"][0]["result"]["symbol_ids"],
            json!(["m1", "m2"])
        );

        let typo = run(
            &json!({"steps": [{"op": "read", "target": "file::methd"}]}),
            mock,
        );
        assert_eq!(typo.result["error"]["code"], "target_not_found");
        let suggestions = typo.result["error"]["detail"]["suggestions"]
            .as_array()
            .expect("suggestions");
        assert_eq!(suggestions.len(), 3);
        assert_eq!(suggestions[0]["selector"], "file::Parent::method");
        assert_eq!(suggestions[1]["selector"], "file::Other::method");
        assert_eq!(suggestions[2]["handle"], "@s3");
    }

    #[test]
    fn test_cmd_splits_literals_without_a_shell() {
        let (mut server, mut store) = fixture(false);
        successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "test", "cmd": "cargo --version"},
            ]}),
        ));
        successful(run(
            &json!({"steps": [
                {"op": "test", "cmd": "tester 'two words' \"another word\" a\\ b '' 'a|b' \"x\\q\""},
            ]}),
            |tool, params| {
                assert_eq!(tool, "run_tests");
                assert_eq!(params["command"], "tester");
                assert_eq!(
                    params["args"],
                    json!(["two words", "another word", "a b", "", "a|b", "x\\q"])
                );
                mock_reply(json!({"passed": true}))
            },
        ));
        for cmd in [
            "cargo && cargo",
            "cargo | other",
            "cargo ; other",
            "cargo $(other)",
            "cargo 'unclosed",
            "cargo\nother",
            "cargo \\",
        ] {
            let reply = run(
                &json!({"steps": [
                    {"op": "test", "cmd": cmd},
                ]}),
                |tool, _| panic!("unexpected {tool}"),
            );
            assert_eq!(reply.result["error"]["code"], "invalid_arguments");
        }
        let reply = run(
            &json!({"steps": [
                {"op": "test", "cmd": "cargo --version", "args": []},
            ]}),
            |tool, _| panic!("unexpected {tool}"),
        );
        assert_eq!(reply.result["error"]["code"], "invalid_arguments");
    }

    #[test]
    fn pr_and_merge_use_canonical_tools_without_opening_a_transaction() {
        let mut seen = Vec::new();
        successful(run(
            &json!({"tx": {"ref": "feature"}, "steps": [
                {"op": "pr", "dry_run": true},
                {"op": "merge", "commits": ["source"]},
                {"op": "merge", "target_ref": "specified", "commits": ["source"]},
            ]}),
            |tool, params| {
                seen.push((tool.to_owned(), params));
                mock_reply(json!({}))
            },
        ));
        assert_eq!(
            seen,
            [
                (
                    "export_pr".into(),
                    json!({"ref": "feature", "dry_run": true})
                ),
                (
                    "merge_branches".into(),
                    json!({"commits": ["source"], "target_ref": "feature"})
                ),
                (
                    "merge_branches".into(),
                    json!({"commits": ["source"], "target_ref": "specified"})
                ),
            ]
        );
    }

    #[test]
    fn write_file_dispatches_and_annotates_symbols() {
        let mut session = SgpSessionState::default();
        let mut pipeline = super::Pipeline {
            hosted_test_queue: false,
            dispatch: |tool: &str, params: Value| {
                assert_eq!(tool, "write_file");
                assert_eq!(
                    params,
                    json!({"tx_id": 2, "path": "new.rs", "content": "fn new() {}"})
                );
                mock_reply(json!({"symbols": [{"symbol_id": "sym_new"}]}))
            },
            tx: super::TxOptions {
                tx_id: Some(2),
                ..super::TxOptions::default()
            },
            warnings: WarningDelivery::default(),
            active_siblings: None,
            session: &mut session,
            active_ref: "main".into(),
            created_branch: false,
            prior: BTreeMap::new(),
            schemas: json!([{
                "name": "write_file",
                "inputSchema": {
                    "properties": {
                        "tx_id": {"type": "integer"},
                        "path": {"type": "string"},
                        "content": {"type": "string"},
                    },
                    "required": ["tx_id", "path", "content"],
                },
            }]),
            results: Vec::new(),
        };
        assert!(super::Op::WriteFile.needs_tx());
        let step = serde_json::from_value(json!({
            "op": "write_file", "path": "new.rs", "content": "fn new() {}",
        }))
        .expect("write_file step");
        let result = pipeline
            .execute(step)
            .unwrap_or_else(|failure| panic!("{}", failure.reason));
        assert_eq!(result["symbols"][0]["handle"], "@s1");
        assert_eq!(result["symbol_ids"], json!(["sym_new"]));
        assert_eq!(result["paths"], json!(["new.rs"]));
    }

    #[test]
    fn standalone_server_keeps_handles_and_ref_per_session() {
        let (mut server, mut store) = fixture(false);
        let mut sgp = |session: &str, params: Value| {
            server.handle(
                &mut store,
                &TextAdapter::new(),
                &ToolRequest {
                    session_id: session.into(),
                    tool: "sgp".into(),
                    params,
                },
            )
        };
        let first = successful(sgp(
            "alpha",
            json!({"steps": [
                {"op": "branch", "action": "create", "name": "feature", "from_ref": "main"},
                {"op": "read", "target": "sym_target"},
            ]}),
        ));
        assert_eq!(
            first["steps"][1]["result"]["symbols"][0]["symbol"]["handle"],
            "@s1"
        );
        let again = successful(sgp(
            "alpha",
            json!({"steps": [{"op": "head"}, {"op": "read", "target": "@s1"}]}),
        ));
        assert_eq!(again["steps"][0]["result"]["ref"], "feature", "{again}");
        assert_eq!(
            again["steps"][1]["result"]["symbol_ids"],
            json!(["sym_target"])
        );

        let other = sgp("beta", json!({"steps": [{"op": "read", "target": "@s1"}]}));
        assert!(!other.ok, "{}", other.result);
        let other = successful(sgp("beta", json!({"steps": [{"op": "head"}]})));
        assert_eq!(other["steps"][0]["result"]["ref"], "main", "{other}");
    }

    #[test]
    fn write_file_and_commit_create_a_real_file_on_the_standalone_server() {
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "write_file", "path": "notes/new.txt", "content": "fresh notes\n"},
                {"op": "commit", "message": "Add notes"},
            ]}),
        ));
        let written = &result["steps"][0]["result"];
        assert_eq!(written["paths"], json!(["notes/new.txt"]), "{result}");
        assert_eq!(written["created_symbols"].as_array().map(Vec::len), Some(1));
        assert_eq!(written["symbols"][0]["handle"], "@s1", "{result}");
        let symbol_id = written["symbol_ids"][0].clone();
        assert!(symbol_id.is_string(), "{result}");
        assert!(
            result["steps"][1]["result"]["commit_id"].is_string(),
            "{result}"
        );
        assert_eq!(result["tx_alive"], false);

        let read = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [{"op": "read", "target": "@s1"}]}),
        ));
        let symbol = &read["steps"][0]["result"]["symbols"][0]["symbol"];
        assert_eq!(symbol["symbol_id"], symbol_id, "{read}");
        assert_eq!(symbol["body"], "fresh notes\n", "{read}");
        let listed = successful(call(
            &mut server,
            &mut store,
            "list_containers",
            json!({"prefix": "notes/", "paths_only": true}),
        ));
        assert!(listed.to_string().contains("notes/new.txt"), "{listed}");
    }
    /// Records every canonical call; `begin_tx` opens tx 7 and `reply` answers the rest.
    fn recording<'a>(
        seen: &'a mut Vec<(String, Value)>,
        reply: impl Fn(&str) -> Value + 'a,
    ) -> impl FnMut(&str, Value) -> ToolResponse + 'a {
        move |tool, params| {
            seen.push((tool.to_owned(), params));
            match tool {
                "begin_tx" => mock_reply(json!({"tx_id": 7})),
                "abort" => mock_reply(json!({"aborted": true})),
                other => mock_reply(reply(other)),
            }
        }
    }

    #[test]
    fn move_routes_dry_run_to_the_plan_tool_and_validates_move_items() {
        let moves = json!([{"from_path": "a.md", "to_path": "b/a.md"}]);
        let mut seen = Vec::new();
        let planned = successful(run(
            &json!({"steps": [{"op": "move", "moves": moves, "dry_run": true}]}),
            recording(
                &mut seen,
                |_| json!({"dry_run": true, "staged": false, "plan": {}}),
            ),
        ));
        assert_eq!(planned["steps"][0]["result"]["staged"], false);
        assert_eq!(planned["tx_alive"], true);
        // `plan_move_containers` has no `dry_run` field: routing implies it.
        assert_eq!(
            seen[1],
            (
                "plan_move_containers".into(),
                json!({"tx_id": 7, "moves": moves})
            )
        );

        let mut seen = Vec::new();
        successful(run(
            &json!({"steps": [
                {"op": "move", "moves": moves, "dry_run": false},
                {"op": "move", "moves": moves},
            ]}),
            recording(
                &mut seen,
                |_| json!({"dry_run": false, "staged": true, "plan": {}}),
            ),
        ));
        assert_eq!(
            seen[1],
            (
                "move_containers".into(),
                json!({"tx_id": 7, "moves": moves, "dry_run": false})
            )
        );
        assert_eq!(
            seen[2],
            (
                "move_containers".into(),
                json!({"tx_id": 7, "moves": moves})
            )
        );

        for bad in [
            json!({"op": "move", "moves": moves, "dry_run": "yes"}),
            json!({"op": "move", "moves": [{"from_path": "a.md"}]}),
            json!({"op": "move", "moves": [{"from_path": "a.md", "to_path": 3}]}),
            json!({"op": "move", "moves": ["a.md"]}),
            json!({"op": "move", "moves": []}),
            json!({"op": "move"}),
        ] {
            let mut seen = Vec::new();
            let reply = run(
                &json!({"steps": [bad]}),
                recording(&mut seen, |_| json!({})),
            );
            assert!(!reply.ok, "{bad}");
            assert_eq!(reply.result["error"]["code"], "invalid_arguments", "{bad}");
            assert!(
                seen.iter().all(|(tool, _)| !tool.contains("move")),
                "{bad}: {seen:?}"
            );
        }
    }

    #[test]
    fn preview_keeps_a_tx_that_would_not_commit_alive() {
        let mut seen = Vec::new();
        let previewed = successful(run(
            &json!({"steps": [
                {"op": "edit", "target": "sym", "body": "new"},
                {"op": "preview"},
            ]}),
            recording(&mut seen, |tool| match tool {
                "preview_tx" => json!({"would_commit": false, "diagnostics": [{"message": "x"}]}),
                _ => json!({"staged": true}),
            }),
        ));
        assert_eq!(previewed["steps"][1]["result"]["would_commit"], false);
        assert_eq!(previewed["tx_alive"], true);
        assert_eq!(previewed["tx_id"], 7);
        assert_eq!(seen[2], ("preview_tx".into(), json!({"tx_id": 7})));
        assert!(seen.iter().all(|(tool, _)| tool != "abort"), "{seen:?}");

        // Against the real server: preview after a staged edit is a dry run of the same tx.
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [
                {"op": "edit", "target": "target.txt::down", "old": "initial", "new": "previewed"},
                {"op": "preview"},
            ]}),
        ));
        let preview = &result["steps"][1]["result"];
        assert!(preview["would_commit"].is_boolean(), "{preview}");
        assert_eq!(preview["tx_id"], result["tx_id"]);
        assert_eq!(result["tx_alive"], true);
        let tx_id = result["tx_id"].clone();
        successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"tx": {"tx_id": tx_id}, "steps": [{"op": "commit", "message": "After preview"}]}),
        ));
    }

    #[test]
    fn impacted_selects_on_a_ref_or_inside_the_tx_and_emits_handles() {
        let plan = |_: &str| {
            json!({
                "tests": [{"symbol_id": "sym_test", "name": "t", "path": "tests/t.rs", "filters": ["t"]}],
                "visited_symbols": 2, "fallback_to_full": false,
            })
        };
        let mut seen = Vec::new();
        let on_ref = successful(run(
            &json!({"tx": {"ref": "feature"}, "steps": [
                {"op": "impacted", "target": "sym_a"},
                {"op": "impacted", "targets": ["sym_a", "sym_b"]},
            ]}),
            recording(&mut seen, plan),
        ));
        assert_eq!(
            seen,
            [
                (
                    "find_impacted_tests".into(),
                    json!({"symbol_ids": ["sym_a"], "ref": "feature"})
                ),
                (
                    "find_impacted_tests".into(),
                    json!({"symbol_ids": ["sym_a", "sym_b"], "ref": "feature"})
                ),
            ]
        );
        let first = &on_ref["steps"][0]["result"];
        assert_eq!(first["tests"][0]["handle"], "@s1");
        assert_eq!(first["symbol_ids"], json!(["sym_test"]));
        assert_eq!(first["paths"], json!(["tests/t.rs"]));
        assert_eq!(on_ref["tx_alive"], false);

        let mut seen = Vec::new();
        let in_tx = successful(run(
            &json!({"steps": [
                {"op": "edit", "target": "sym_a", "body": "new"},
                {"op": "impacted"},
            ]}),
            recording(&mut seen, plan),
        ));
        assert_eq!(seen[2], ("find_impacted_tests".into(), json!({"tx_id": 7})));
        assert_eq!(in_tx["steps"][1]["result"]["tests"][0]["handle"], "@s1");
        assert_eq!(in_tx["tx_alive"], true);

        for steps in [
            json!([{"op": "impacted"}]),
            json!([{"op": "impacted", "targets": []}]),
        ] {
            let reply = run(&json!({"steps": steps}), |tool, _| {
                panic!("unexpected {tool}")
            });
            assert_eq!(
                reply.result["error"]["code"], "invalid_arguments",
                "{steps}"
            );
        }

        // Against the real server: a committed ref with a selector target.
        let (mut server, mut store) = fixture(false);
        let result = successful(call(
            &mut server,
            &mut store,
            "sgp",
            json!({"steps": [{"op": "impacted", "target": "target.txt::down"}]}),
        ));
        let plan = &result["steps"][0]["result"];
        assert!(plan["tests"].is_array(), "{plan}");
        assert!(
            plan["symbol_ids"].is_array() && plan["paths"].is_array(),
            "{plan}"
        );
        assert_eq!(result["tx_alive"], false);
    }

    #[test]
    fn export_git_projects_the_active_ref_without_a_transaction() {
        let mut seen = Vec::new();
        successful(run(
            &json!({"tx": {"ref": "feature"}, "steps": [
                {"op": "export_git", "out_dir": "/tmp/out", "surgical": true},
            ]}),
            recording(&mut seen, |_| json!({"files_written": 1})),
        ));
        assert_eq!(
            seen,
            [(
                "export_git".into(),
                json!({"out_dir": "/tmp/out", "surgical": true, "ref": "feature"})
            )]
        );
        let reply = run(&json!({"steps": [{"op": "export_git"}]}), |tool, _| {
            panic!("unexpected {tool}")
        });
        assert_eq!(reply.result["error"]["code"], "invalid_arguments");
    }

    #[test]
    fn stdio_boundary_enforces_the_sgp_profile_only_when_asked() {
        let jsonrpc = |server: &mut McpServer, store: &mut MemoryStore, name: &str, args: Value| {
            server
                .handle_jsonrpc(
                    store,
                    &TextAdapter::new(),
                    "sgp-test",
                    &json!({"jsonrpc": "2.0", "id": 3, "method": "tools/call",
                            "params": {"name": name, "arguments": args}}),
                )
                .expect("reply")
        };
        let (server, mut store) = fixture(false);
        let mut enforced = server.with_enforce_tool_profile(true);
        for tool in ["head", "read_container", "write_file"] {
            let refused = jsonrpc(&mut enforced, &mut store, tool, json!({}));
            assert_eq!(
                refused["error"]["code"],
                crate::SGP_ONLY_ERROR_CODE,
                "{refused}"
            );
            let message = refused["error"]["message"].as_str().expect("message");
            assert!(message.contains(&format!("`{tool}`")), "{message}");
            assert!(message.contains("`sgp` profile"), "{message}");
        }
        let ran = jsonrpc(
            &mut enforced,
            &mut store,
            "sgp",
            json!({"steps": [{"op": "head"}, {"op": "read", "target": "target.txt::down"}]}),
        );
        assert_eq!(ran["result"]["isError"], false, "{ran}");
        // Embedded hosts (sace-server's backend) keep dispatching canonical tools.
        let (mut embedded, mut store) = fixture(false);
        let head = jsonrpc(&mut embedded, &mut store, "head", json!({}));
        assert_eq!(head["result"]["isError"], false, "{head}");
        // Explicit non-sgp profiles stay an escape hatch even when enforcing.
        let (server, mut store) = fixture(false);
        let mut core = server
            .with_tool_profile(ToolProfile::Core)
            .with_enforce_tool_profile(true);
        let head = jsonrpc(&mut core, &mut store, "head", json!({}));
        assert_eq!(head["result"]["isError"], false, "{head}");
    }
}

/// Execute an SGP pipeline with the hosted test queue available for staged transactions.
///
/// The host must authorize canonical calls and enforce transaction ownership before dispatch.
#[must_use]
pub fn run_hosted(
    params: &Value,
    session: &mut SgpSessionState,
    dispatch: impl FnMut(&str, Value) -> ToolResponse,
) -> ToolResponse {
    run_pipeline(params, session, true, dispatch)
}

fn run_pipeline(
    params: &Value,
    session: &mut SgpSessionState,
    hosted_test_queue: bool,
    dispatch: impl FnMut(&str, Value) -> ToolResponse,
) -> ToolResponse {
    let active_ref = session.active_ref().unwrap_or("main").to_owned();
    let mut pipeline = Pipeline {
        dispatch,
        hosted_test_queue,
        tx: TxOptions::default(),
        warnings: WarningDelivery::default(),
        active_siblings: None,
        session,
        active_ref,
        created_branch: false,
        prior: BTreeMap::new(),
        schemas: McpServer::tool_schemas(),
        results: Vec::new(),
    };
    let request = match serde_json::from_value::<Request>(params.clone()) {
        Ok(request) if !request.steps.is_empty() => request,
        Ok(_) => {
            return pipeline.finish(Some((
                0,
                "pipeline",
                Failure::input("steps must be non-empty"),
            )));
        }
        Err(error) => {
            return pipeline.finish(Some((0, "pipeline", Failure::input(error.to_string()))));
        }
    };
    pipeline.tx = request.tx;
    if let Err((index, op, failure)) = preflight_step_layout(&request.steps) {
        pipeline.tx.auto_abort_on_error = false;
        return pipeline.finish(Some((index, op, failure)));
    }
    if let Some(ref_name) = &pipeline.tx.ref_name {
        pipeline.active_ref.clone_from(ref_name);
    }
    let mut open_tx = pipeline.tx.tx_id.is_none()
        && request
            .steps
            .iter()
            .any(|step| serde_json::from_value::<Op>(step["op"].clone()).is_ok_and(Op::needs_tx));
    let step_count = request.steps.len();
    let mut barrier = None;
    for (index, mut raw) in request.steps.into_iter().enumerate() {
        let op = raw["op"].as_str().unwrap_or("").to_owned();
        let outcome = (|| {
            if let Some(fields) = raw.as_object_mut() {
                for (key, value) in fields {
                    if key != "op" && key != "id" {
                        resolve_refs(value, &pipeline.prior, &pipeline.results)?;
                    }
                }
            }
            let step: Step =
                serde_json::from_value(raw).map_err(|error| Failure::input(error.to_string()))?;
            if open_tx && !matches!(step.op, Op::Head | Op::Branch) {
                begin_pipeline_tx(&mut pipeline)?;
                open_tx = false;
            }
            let id = step.id.clone();
            let result = pipeline.execute(step)?;
            if let Some(id) = &id {
                pipeline.prior.insert(id.clone(), index);
            }
            Ok(json!({ "id": id, "op": op, "result": result }))
        })();
        match outcome {
            Ok(result) => {
                barrier = pause_for_test(&op, &result["result"], step_count - index - 1);
                pipeline.results.push(result);
                if barrier.is_some() {
                    break;
                }
            }
            Err(failure) => return pipeline.finish(Some((index, &op, failure))),
        }
    }
    if !pipeline.created_branch
        && let Some(ref_name) = pipeline.tx.ref_name.take()
    {
        pipeline.session.set_active_ref(ref_name);
    }
    let mut response = pipeline.finish(None);
    if let Some(barrier) = barrier {
        response.result["test_barrier"] = barrier;
    }
    response
}

fn pause_for_test(op: &str, result: &Value, remaining_steps: usize) -> Option<Value> {
    let status = result["status"].as_str();
    let in_progress = matches!(status, Some("queued" | "running"));
    if !(op == "test" && in_progress || op == "test_status" && status != Some("passed")) {
        return None;
    }
    let hint = if in_progress {
        "Poll test_status with job_id. Resume deferred steps once it passes."
    } else {
        "Inspect the test result and rerun the test before committing."
    };
    Some(json!({
        "job_id": result["job_id"],
        "status": status,
        "remaining_steps": remaining_steps,
        "hint": hint,
    }))
}

fn poll_hosted_test<D: FnMut(&str, Value) -> ToolResponse>(
    pipeline: &mut Pipeline<'_, D>,
    args: Map<String, Value>,
) -> Result<Value, Failure> {
    if !pipeline.hosted_test_queue {
        return Err(Failure::input(
            "test_status is available on hosted SGP sessions",
        ));
    }
    let params = test_status_params(args)?;
    let result = check_reply("test_status", pipeline.invoke("test_status", params))?;
    if let Some(id) = pipeline.tx.tx_id
        && result["tx_id"].as_u64() != Some(id)
    {
        return Err(Failure::new(
            "test_stale",
            "the test job belongs to a different transaction",
            "Poll with the transaction returned in the queued test response.",
        ));
    }
    Ok(result)
}

/// Convert the command shorthands accepted by SGP into the canonical argv forms.
fn normalize_test_args(args: &mut Map<String, Value>) -> Result<(), Failure> {
    if let Some(Value::Array(words)) = args.get("command") {
        if args.contains_key("args") {
            return Err(Failure::input("use command argv or command plus args"));
        }
        let Some((program, operands)) = words.split_first() else {
            return Err(Failure::input("command argv must contain a program"));
        };
        if program.as_str().is_none_or(str::is_empty) || operands.iter().any(|arg| !arg.is_string())
        {
            return Err(Failure::input("command argv must contain strings"));
        }
        let operands = json!(operands);
        let program = program.clone();
        args.insert("command".into(), program);
        args.insert("args".into(), operands);
    } else if !args.contains_key("args")
        && let Some(command) = args.get("command").and_then(Value::as_str)
        && command.split_ascii_whitespace().next() == Some("cargo")
        && command.split_ascii_whitespace().count() > 1
    {
        // Preserve explicitly named executables, including paths containing spaces. Only
        // recognize an accidental Cargo command line when there is no explicit args field.
        let words = split_test_argv(command)?;
        let params = json!(words[1..]);
        args.insert("command".into(), json!("cargo"));
        args.insert("args".into(), params);
    }
    if let Some(Value::Array(commands)) = args.get_mut("commands") {
        for command in commands {
            if let Some(line) = command.as_str() {
                *command = json!(split_test_argv(line)?);
            }
        }
    }
    Ok(())
}

/// Split simple argv text. Quoted arguments and shell syntax require explicit argv arrays.
fn split_test_argv(line: &str) -> Result<Vec<&str>, Failure> {
    const SHELL_SYNTAX: &[u8] = b"|&;<>()$\x60\\\"'{}*?[]~#\n\r\0";
    let words: Vec<_> = line.split_ascii_whitespace().collect();
    if words.is_empty() || line.bytes().any(|b| SHELL_SYNTAX.contains(&b)) {
        return Err(Failure::new(
            "invalid_arguments",
            "test command must be an argv array when it contains quoting or shell syntax",
            "Use commands: [[\"cargo\", \"test\"]] or pass command and args separately. SGP does not invoke a shell.",
        ));
    }
    Ok(words)
}

/// SGP list supports a result limit even on hosts whose canonical list cannot take one.
fn take_list_limit(op: Op, args: &mut Map<String, Value>) -> Result<Option<usize>, Failure> {
    if op != Op::List {
        return Ok(None);
    }
    args.remove("limit")
        .map(|limit| {
            limit
                .as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .filter(|n| *n != 0)
                .ok_or_else(|| Failure::input("list limit must be a positive integer"))
        })
        .transpose()
}

fn limit_list_reply(result: &mut Value, limit: Option<usize>) {
    if let Some(limit) = limit
        && let Some(containers) = result["containers"].as_array_mut()
        && containers.len() > limit
    {
        containers.truncate(limit);
        result["truncated"] = json!(true);
    }
}

/// Validate the static structure before opening a transaction or dispatching any step.
fn preflight_step_layout(steps: &[Value]) -> Result<(), (usize, &str, Failure)> {
    let mut ids = BTreeSet::new();
    for (index, step) in steps.iter().enumerate() {
        let op = step["op"].as_str().unwrap_or("");
        let parsed = serde_json::from_value::<Op>(step["op"].clone()).map_err(|_| {
            (
                index,
                op,
                Failure::new(
                    "invalid_op",
                    format!("unknown SGP operation: {op:?}"),
                    "Choose an op from valid_ops.",
                ),
            )
        })?;
        if matches!(parsed, Op::Commit | Op::Abort) && index + 1 != steps.len() {
            return Err((
                index,
                op,
                Failure::input("commit and abort must be the last step"),
            ));
        }
        if let Some(id) = step.get("id").filter(|id| !id.is_null())
            && !id.as_str().is_some_and(|id| valid_id(id) && ids.insert(id))
        {
            return Err((
                index,
                op,
                Failure::input(
                    "step IDs must be unique and contain only letters, digits, underscores or hyphens",
                ),
            ));
        }
    }
    Ok(())
}

/// Interpret a missing SGP suite name as an obvious shell-free Cargo test command: the
/// `cargo test ...` argv it stands for (`None` unless it is one).
pub fn cargo_suite_fallback(name: &str) -> Option<Vec<&str>> {
    let argv = split_test_argv(name).ok()?;
    matches!(argv.as_slice(), ["cargo", "test", ..]).then_some(argv)
}

fn test_status_params(args: Map<String, Value>) -> Result<Value, Failure> {
    if args
        .keys()
        .any(|key| !matches!(key.as_str(), "job_id" | "wait_ms"))
    {
        return Err(Failure::input("test_status takes only job_id and wait_ms"));
    }
    if args
        .get("job_id")
        .and_then(Value::as_str)
        .is_none_or(str::is_empty)
    {
        return Err(Failure::input("test_status requires a non-empty job_id"));
    }
    if args.get("wait_ms").is_some_and(|wait| !wait.is_u64()) {
        return Err(Failure::input(
            "test_status wait_ms must be an unsigned integer",
        ));
    }
    Ok(Value::Object(args))
}

#[cfg(test)]
mod hosted_queue_tests {
    use super::*;

    fn hosted(params: &Value, dispatch: impl FnMut(&str, Value) -> ToolResponse) -> ToolResponse {
        run_hosted(params, &mut SgpSessionState::default(), dispatch)
    }

    fn reply(ok: bool, result: Value) -> ToolResponse {
        ToolResponse {
            ok,
            warnings: WarningDelivery::default(),
            result,
        }
    }

    #[test]
    fn queue_admission_defers_commit_without_aborting_staged_edits() {
        let response = hosted(
            &json!({
                "tx": {"tx_id": 7},
                "steps": [
                    {"op": "edit", "target": "sym_demo", "old": "old", "new": "new"},
                    {"op": "test", "command": "cargo", "args": ["test"]},
                    {"op": "commit"}
                ]
            }),
            |tool, args| match tool {
                "replace_in_symbol" => reply(true, json!({"staged": true})),
                "run_tests" => {
                    assert_eq!(args["queue_on_busy"], true);
                    assert_eq!(args["tx_id"], 7);
                    reply(
                        true,
                        json!({"status": "queued", "job_id": "job-7", "tx_id": 7}),
                    )
                }
                unexpected => panic!("queued pipeline dispatched {unexpected}"),
            },
        );
        assert!(response.ok, "{:?}", response.result);
        assert_eq!(response.result["tx_id"], 7);
        assert_eq!(response.result["steps"].as_array().map(Vec::len), Some(2));
        assert_eq!(response.result["test_barrier"]["status"], "queued");
        assert_eq!(response.result["test_barrier"]["remaining_steps"], 1);
    }

    #[test]
    fn status_allows_commit_only_after_a_passing_result() {
        for status in ["running", "failed", "passed"] {
            let mut committed = false;
            let response = hosted(
                &json!({
                    "tx": {"tx_id": 7},
                    "steps": [
                        {"op": "test_status", "job_id": "job-7", "wait_ms": 100},
                        {"op": "commit"}
                    ]
                }),
                |tool, args| match tool {
                    "test_status" => {
                        assert_eq!(args["job_id"], "job-7");
                        assert_eq!(args["wait_ms"], 100);
                        reply(
                            true,
                            json!({"status": status, "job_id": "job-7", "tx_id": 7}),
                        )
                    }
                    "commit" => {
                        committed = true;
                        reply(true, json!({"commit_id": "c1"}))
                    }
                    unexpected => panic!("polling dispatched {unexpected}"),
                },
            );
            assert!(response.ok, "{:?}", response.result);
            assert_eq!(committed, status == "passed");
            assert_eq!(response.result["tx_alive"], status != "passed");
        }
    }

    #[test]
    fn pending_commit_error_keeps_staged_edits_without_opt_in() {
        let response = hosted(
            &json!({"tx": {"tx_id": 7}, "steps": [{"op": "commit"}]}),
            |tool, _| {
                assert_eq!(tool, "commit");
                reply(false, json!({"code": "test_pending", "job_id": "job-7"}))
            },
        );
        assert!(!response.ok);
        assert_eq!(response.result["error"]["code"], "test_pending");
        assert_eq!(response.result["tx_id"], 7);
        assert_eq!(response.result["tx_alive"], true);
    }

    #[test]
    fn a_missing_job_does_not_discard_the_staged_transaction() {
        let response = hosted(
            &json!({
                "tx": {"tx_id": 7},
                "steps": [{"op": "test_status", "job_id": "missing"}]
            }),
            |tool, _| {
                assert_eq!(tool, "test_status");
                reply(false, json!({"code": "test_job_not_found"}))
            },
        );
        assert!(!response.ok);
        assert_eq!(response.result["error"]["code"], "test_job_not_found");
        assert_eq!(response.result["tx_id"], 7);
    }

    #[test]
    fn stdio_tests_use_the_existing_synchronous_dispatch() {
        let response = run(
            &json!({
                "tx": {"tx_id": 7},
                "steps": [{"op": "test", "command": "cargo", "args": ["test"]}]
            }),
            |tool, args| {
                assert_eq!(tool, "run_tests");
                assert!(args.get("queue_on_busy").is_none());
                reply(true, json!({"passed": true}))
            },
        );
        assert!(response.ok, "{:?}", response.result);
    }

    #[test]
    fn invalid_pipeline_layout_leaves_a_staged_transaction_untouched() {
        let response = hosted(
            &json!({
                "tx": {"tx_id": 7},
                "steps": [
                    {"op": "test", "id": "same", "command": "cargo", "args": ["test"]},
                    {"op": "commit", "id": "same"}
                ]
            }),
            |tool, _| panic!("invalid pipeline dispatched {tool}"),
        );
        assert!(!response.ok);
        assert_eq!(response.result["error"]["step_index"], 1);
        assert_eq!(response.result["tx_id"], 7);
    }

    #[test]
    fn list_limits_paths_before_exposing_bindings() {
        let response = run(
            &json!({"steps": [{"op": "list", "paths_only": true, "limit": 1}]}),
            |tool, params| {
                assert_eq!(tool, "list_containers");
                assert!(params.get("limit").is_none());
                reply(true, json!({"containers": ["a.rs", "b.rs"]}))
            },
        );
        assert!(response.ok, "{:?}", response.result);
        let list = &response.result["steps"][0]["result"];
        assert_eq!(list["paths"], json!(["a.rs"]));
        assert_eq!(list["truncated"], true);
    }

    #[test]
    fn only_shell_free_cargo_tests_are_suite_fallbacks() {
        assert_eq!(
            cargo_suite_fallback("cargo test -p sace-mcp"),
            Some(vec!["cargo", "test", "-p", "sace-mcp"])
        );
        assert!(cargo_suite_fallback("cargo test; echo wrong").is_none());
        assert!(cargo_suite_fallback("cargo build").is_none());
        assert!(cargo_suite_fallback("release suite").is_none());
    }

    #[test]
    fn handles_survive_the_hosted_test_barrier() {
        let mut session = SgpSessionState::default();
        let queued = run_hosted(
            &json!({"tx": {"tx_id": 7}, "steps": [
                {"op": "read", "target": "sym_demo"},
                {"op": "test", "cmd": "cargo test"},
                {"op": "commit"}
            ]}),
            &mut session,
            |tool, _| match tool {
                "read_symbols" => reply(
                    true,
                    json!({"symbols": [
                        {"symbol": {"symbol_id": "sym_demo"}}
                    ]}),
                ),
                "run_tests" => reply(
                    true,
                    json!({
                        "status": "queued", "job_id": "job-7", "tx_id": 7
                    }),
                ),
                unexpected => panic!("queued pipeline dispatched {unexpected}"),
            },
        );
        assert!(queued.ok, "{:?}", queued.result);
        assert_eq!(queued.result["test_barrier"]["job_id"], "job-7");
        let handle = &queued.result["steps"][0]["result"]["symbols"][0]["symbol"]["handle"];
        assert_eq!(handle.as_str(), Some("@s1"));

        let resumed = run_hosted(
            &json!({"tx": {"tx_id": 7}, "steps": [
                {"op": "test_status", "job_id": "job-7"},
                {"op": "read", "target": handle},
                {"op": "commit"}
            ]}),
            &mut session,
            |tool, args| match tool {
                "test_status" => reply(
                    true,
                    json!({
                        "status": "passed", "job_id": "job-7", "tx_id": 7
                    }),
                ),
                "read_symbols" => {
                    assert_eq!(args["symbol_ids"], json!(["sym_demo"]));
                    reply(true, json!({"symbols": []}))
                }
                "commit" => reply(true, json!({"commit_id": "c1"})),
                unexpected => panic!("resuming dispatched {unexpected}"),
            },
        );
        assert!(resumed.ok, "{:?}", resumed.result);
        assert_eq!(resumed.result["tx_alive"], false);
    }
}
