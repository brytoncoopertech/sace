//! The single, exhaustive MCP tool registry (issue #215).
//!
//! Every MCP tool is one [`McpTool`] variant, and [`McpTool::descriptor`] is an exhaustive
//! `match`: a new tool cannot compile without declaring the role it needs, its scheduler lane,
//! whether its writes are checked against the repository's `sace.toml` policy, and how a host
//! runs it relative to the runtime / writer lock. `sace-server` derives its role check
//! (`mcp_http::required_role`), lane admission (`scheduler::tool_lane`) and off-lock routing
//! (`repo_backend`) from this table, and [`McpServer::handle`](crate::McpServer::handle) loads the
//! repository policy for exactly the tools that declare [`ToolDescriptor::requires_repo_policy`].
//! A name that is not a registered tool fails closed: [`ToolDescriptor::UNKNOWN`] (admin only,
//! fast lane, run under the lock).

use std::fmt;

/// Minimum caller role of a tool (ordered: `Read < Commit < Admin`). `sace-server` maps it onto
/// its authentication role one-to-one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ToolRole {
    /// Read-only graph queries (`sgp` authorizes each subcall again).
    Read,
    /// Stages, commits, moves refs, or runs commands in a sandbox projected from SACE state.
    Commit,
    /// Takes caller-supplied host paths, runs host processes outside a projection, or touches GC.
    Admin,
}

/// Scheduler lane of a tool (Model 27, `models/server_scheduler_lanes.qnt`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ToolLane {
    /// Reads and staging: never refused.
    FastAst,
    /// `Compile` with a `tx_id` (`commit` / `preview_tx` run `validate_scoped`), else `FastAst`.
    CompileOnTx,
    /// A heavy external process (tests, generators): weighted test admission.
    Test,
}

/// How a host runs a tool relative to the runtime's server lock and the store's writer
/// connection (issue #64).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OffLockMode {
    /// The whole call runs under the server lock and the writer connection.
    Locked,
    /// Without a `tx_id`: a pooled reader over read-only connections. With one: locked.
    PooledRead,
    /// With a `tx_id`: on a detached copy of the tx (no lock, no writer connection), installed
    /// back in one microsecond critical section when [`ToolDescriptor::is_tx_stage_tool`]. Without
    /// one: locked.
    TxDetached,
    /// Both [`Self::PooledRead`] (no `tx_id`) and a detached tx read (with one).
    PooledOrTxDetached,
    /// A dedicated host path that releases every lock for its slow phase (`run_tests`,
    /// `preview_tx`, `commit`'s Phase 1, `export_git`, `export_pr`, `apply_edits`, ...).
    Dedicated,
}

/// What a host must know about one tool. Built only by [`McpTool::descriptor`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ToolDescriptor {
    pub required_role: ToolRole,
    pub scheduler_lane: ToolLane,
    /// Load the target ref's `sace.toml` policy into the engine before the call, so its staged
    /// writes (and commit) are policy-checked.
    pub requires_repo_policy: bool,
    pub off_lock_mode: OffLockMode,
    /// The call may stage into its tx: run detached, the tx is marked busy (one staging call per
    /// tx at a time) and the staged copy is installed back atomically.
    pub is_tx_stage_tool: bool,
}

impl ToolDescriptor {
    /// Descriptor of a name that is not a registered tool: fail closed.
    pub const UNKNOWN: Self = Self {
        required_role: ToolRole::Admin,
        scheduler_lane: ToolLane::FastAst,
        requires_repo_policy: false,
        off_lock_mode: OffLockMode::Locked,
        is_tx_stage_tool: false,
    };

    /// The descriptor of `name`, [`Self::UNKNOWN`] for an unregistered name.
    #[must_use]
    pub fn of(name: &str) -> Self {
        McpTool::from_name(name).map_or(Self::UNKNOWN, McpTool::descriptor)
    }

    /// Runs on the lock-free pooled read path without a `tx_id`.
    #[must_use]
    pub const fn pooled_read(self) -> bool {
        matches!(
            self.off_lock_mode,
            OffLockMode::PooledRead | OffLockMode::PooledOrTxDetached
        )
    }

    /// Runs as a detached tx READ with a `tx_id`.
    #[must_use]
    pub const fn tx_detached_read(self) -> bool {
        !self.is_tx_stage_tool
            && matches!(
                self.off_lock_mode,
                OffLockMode::TxDetached | OffLockMode::PooledOrTxDetached
            )
    }

    /// Runs as a detached tx STAGING call with a `tx_id`.
    #[must_use]
    pub const fn tx_detached_stage(self) -> bool {
        self.is_tx_stage_tool && matches!(self.off_lock_mode, OffLockMode::TxDetached)
    }
}

macro_rules! mcp_tools {
    ($($variant:ident => $name:literal,)+) => {
        /// Every MCP tool a SACE host serves.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum McpTool {
            $($variant,)+
        }

        impl McpTool {
            /// Every tool, in declaration order.
            pub const ALL: &'static [Self] = &[$(Self::$variant,)+];

            /// The tool's wire name.
            #[must_use]
            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)+
                }
            }

            /// The tool named `name`, if registered.
            #[must_use]
            pub fn from_name(name: &str) -> Option<Self> {
                match name {
                    $($name => Some(Self::$variant),)+
                    _ => None,
                }
            }
        }
    };
}

mcp_tools! {
    Sgp => "sgp",
    Head => "head",
    ListContainers => "list_containers",
    SearchSymbols => "search_symbols",
    GrepGraph => "grep_graph",
    ReadSymbol => "read_symbol",
    ReadSymbols => "read_symbols",
    ReadNeighborhood => "read_neighborhood",
    ReadDependency => "read_dependency",
    ReadContainer => "read_container",
    Callers => "callers",
    PreviewMerge => "preview_merge",
    LogCommits => "log_commits",
    CommitInfo => "commit_info",
    DiffRefs => "diff_refs",
    FindImpactedTests => "find_impacted_tests",
    GraphHealth => "graph_health",
    ListUnresolved => "list_unresolved",
    ListBranches => "list_branches",
    BeginTx => "begin_tx",
    WriteSymbol => "write_symbol",
    WriteFile => "write_file",
    ReplaceInSymbol => "replace_in_symbol",
    RenameSymbol => "rename_symbol",
    MoveSymbol => "move_symbol",
    DeleteSymbol => "delete_symbol",
    RebaseTx => "rebase_tx",
    Commit => "commit",
    ApplyEdits => "apply_edits",
    Abort => "abort",
    MergeBranches => "merge_branches",
    CreateBranch => "create_branch",
    DeleteBranch => "delete_branch",
    CreateContainer => "create_container",
    DeleteContainer => "delete_container",
    UpdateContainerImports => "update_container_imports",
    MoveContainers => "move_containers",
    PlanMoveContainers => "plan_move_containers",
    CreateSymbol => "create_symbol",
    StageBatch => "stage_batch",
    DiffTx => "diff_tx",
    PreviewTx => "preview_tx",
    RunTests => "run_tests",
    TestStatus => "test_status",
    RunCodegen => "run_codegen",
    InstallPackages => "install_packages",
    ExportPr => "export_pr",
    ExportGit => "export_git",
    SyncFromGit => "sync_from_git",
    PullFromGit => "pull_from_git",
    SlicePr => "slice_pr",
    GcSweep => "gc_sweep",
}

impl McpTool {
    /// The tool's [`ToolDescriptor`]. Exhaustive: a new variant must declare all of it.
    #[must_use]
    pub const fn descriptor(self) -> ToolDescriptor {
        use OffLockMode::{Dedicated, Locked, PooledOrTxDetached, PooledRead, TxDetached};
        use ToolLane::{CompileOnTx, FastAst, Test};
        use ToolRole::{Admin, Commit, Read};
        // (role, lane, requires_repo_policy, off_lock_mode, is_tx_stage_tool)
        let (required_role, scheduler_lane, requires_repo_policy, off_lock_mode, is_tx_stage_tool) =
            match self {
                // SGP authorizes each canonical subcall independently.
                Self::Sgp => (Read, FastAst, false, Locked, false),
                Self::Head
                | Self::ListContainers
                | Self::SearchSymbols
                | Self::GrepGraph
                | Self::ReadSymbol
                | Self::ReadSymbols
                | Self::ReadNeighborhood
                | Self::ReadDependency
                | Self::ReadContainer
                | Self::Callers
                | Self::PreviewMerge
                | Self::LogCommits
                | Self::CommitInfo
                | Self::FindImpactedTests
                | Self::GraphHealth
                | Self::ListUnresolved
                | Self::ListBranches => (Read, FastAst, false, PooledOrTxDetached, false),
                Self::DiffRefs => (Read, FastAst, false, PooledRead, false),
                // A plan is a pure dry run over a detached tx copy (#281): never under the
                // runtime lock, however long a large workspace takes to plan.
                Self::DiffTx | Self::PlanMoveContainers => {
                    (Commit, FastAst, false, TxDetached, false)
                }
                Self::WriteSymbol
                | Self::WriteFile
                | Self::ReplaceInSymbol
                | Self::RenameSymbol
                | Self::MoveSymbol
                | Self::DeleteSymbol
                | Self::CreateContainer
                | Self::DeleteContainer
                | Self::UpdateContainerImports
                | Self::MoveContainers
                | Self::CreateSymbol => (Commit, FastAst, true, TxDetached, true),
                // Every op of a batch is dispatched (and policy-checked) as its own tool.
                Self::StageBatch => (Commit, FastAst, false, TxDetached, true),
                Self::RebaseTx => (Commit, FastAst, true, Locked, false),
                Self::Commit => (Commit, CompileOnTx, true, Dedicated, false),
                Self::PreviewTx => (Commit, CompileOnTx, false, Dedicated, false),
                Self::BeginTx => (Commit, FastAst, false, Dedicated, false),
                // `merge_branches` builds its mandatory policy context itself (issue #212).
                Self::Abort | Self::CreateBranch | Self::DeleteBranch | Self::MergeBranches => {
                    (Commit, FastAst, false, Locked, false)
                }
                Self::ApplyEdits | Self::TestStatus | Self::ExportPr => {
                    (Commit, FastAst, false, Dedicated, false)
                }
                Self::RunTests => (Commit, Test, false, Dedicated, false),
                // Generators run on a detached tx copy (no runtime lock / writer connection for
                // up to their timeout) and stage their outputs under the repository policy.
                Self::RunCodegen => (Commit, Test, true, TxDetached, true),
                Self::InstallPackages => (Admin, FastAst, false, Locked, false),
                Self::ExportGit => (Admin, FastAst, false, Dedicated, false),
                Self::SyncFromGit | Self::PullFromGit | Self::SlicePr | Self::GcSweep => {
                    (Admin, FastAst, false, Locked, false)
                }
            };
        ToolDescriptor {
            required_role,
            scheduler_lane,
            requires_repo_policy,
            off_lock_mode,
            is_tx_stage_tool,
        }
    }
}

impl fmt::Display for McpTool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[cfg(test)]
mod tests {
    use super::{McpTool, OffLockMode, ToolDescriptor, ToolLane, ToolRole};
    use crate::McpServer;
    use crate::tool_profiles::ToolProfile;
    use serde_json::Value;
    use std::collections::BTreeSet;

    #[test]
    fn names_round_trip_and_are_unique() {
        let names: BTreeSet<&str> = McpTool::ALL.iter().map(|t| t.name()).collect();
        assert_eq!(names.len(), McpTool::ALL.len());
        for tool in McpTool::ALL {
            assert_eq!(McpTool::from_name(tool.name()), Some(*tool));
        }
        assert_eq!(McpTool::from_name("no_such_tool"), None);
        assert_eq!(ToolDescriptor::of("no_such_tool"), ToolDescriptor::UNKNOWN);
        assert_eq!(ToolDescriptor::UNKNOWN.required_role, ToolRole::Admin);
    }

    /// Every advertised tool schema is a registered tool, so no tool can reach a host without a
    /// descriptor.
    #[test]
    fn every_advertised_schema_is_registered() {
        let Value::Array(tools) = McpServer::tool_schemas_for(ToolProfile::Full) else {
            panic!("tool schemas are an array");
        };
        for tool in tools {
            let name = tool["name"].as_str().unwrap_or_default();
            assert!(
                McpTool::from_name(name).is_some(),
                "unregistered tool `{name}`"
            );
        }
    }

    #[test]
    fn run_codegen_is_a_policy_checked_off_lock_commit_tool() {
        let d = McpTool::RunCodegen.descriptor();
        assert_eq!(d.required_role, ToolRole::Commit);
        assert_eq!(d.scheduler_lane, ToolLane::Test);
        assert!(d.requires_repo_policy);
        assert_eq!(d.off_lock_mode, OffLockMode::TxDetached);
        assert!(d.tx_detached_stage() && !d.tx_detached_read() && !d.pooled_read());
    }

    /// #281: a move plan is a pure dry run, served off the runtime lock on a detached tx copy.
    #[test]
    fn plan_move_containers_is_a_detached_tx_read() {
        let d = McpTool::PlanMoveContainers.descriptor();
        assert_eq!(d.off_lock_mode, OffLockMode::TxDetached);
        assert!(d.tx_detached_read() && !d.tx_detached_stage() && !d.pooled_read());
        assert!(!d.requires_repo_policy);
    }

    #[test]
    fn stage_tools_are_detached_and_policy_checked() {
        for tool in McpTool::ALL {
            let d = tool.descriptor();
            if d.is_tx_stage_tool {
                assert_eq!(d.off_lock_mode, OffLockMode::TxDetached, "{tool}");
                assert!(d.required_role >= ToolRole::Commit, "{tool}");
                // A batch is checked per op.
                assert!(
                    d.requires_repo_policy || *tool == McpTool::StageBatch,
                    "{tool}"
                );
            }
            if d.pooled_read() || d.tx_detached_read() {
                assert!(!d.requires_repo_policy, "{tool}");
            }
        }
    }
}
