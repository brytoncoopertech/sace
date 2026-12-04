//! MCP Streamable HTTP transport (`2025-03-26` spec) over `/v1/repos/{repo}/mcp`.
//!
//! * `POST` carries one JSON-RPC message (or a batch). `initialize` mints an `Mcp-Session-Id`
//!   bound to the authenticated agent and repo; every later request must present it. Replies are
//!   plain JSON (`Accept: application/json`) or one SSE `message` event per reply
//!   (`Accept: text/event-stream` only). A single `tools/call` carrying
//!   `params._meta.progressToken` from a client that accepts `text/event-stream` is answered as a
//!   live SSE stream instead: `notifications/progress` every [`McpEnv::progress_interval`] while
//!   the tool runs, then the reply (SSE-only clients without a token get `: keepalive` comments),
//!   so long `commit` / `run_tests` calls never trip a client's inactivity timeout.
//! * `GET` opens the session's server-initiated SSE notification stream (commits landing on the
//!   repo, stale-contract warnings piggybacked on this session's tool calls).
//! * `DELETE` terminates the session and aborts the transactions it still holds open.
//! * `?profile=full|core|graph` on the URL picks the `tools/list` profile of that request (#72,
//!   default `serve --tool-profile` / `SACE_TOOL_PROFILE`, else `full`); it never changes what
//!   `tools/call` accepts.
//!
//! Sessions are stateless ([`crate::session_token`]): an `Mcp-Session-Id` is an HMAC-SHA256-signed
//! `(repo, agent, nonce)` token, and the session table is only a RAM cache. A token missing from
//! it (server restart, cache eviction) is verified and rehydrated transparently, never answered
//! with `SESSION_NOT_FOUND`; tampered, foreign-key, wrong-agent and wrong-repo tokens are refused.
//!
//! Identity is never taken from the client: `begin_tx` is always authored by the Bearer-token
//! agent, and every `tx_id`-scoped tool is refused unless that agent opened the tx over this
//! transport. `Idempotency-Key` makes `tools/call` retries exactly-once per (repo, agent, key).

use crate::AppState;
use crate::auth::{AgentClaims, Role};
use crate::events::{BusMessage, RepoEvent};
use crate::request_log::{self, RequestLog, RpcErrorCode, log_wait};
use crate::session_token::SessionSigner;
use crate::telemetry::{self, MetricEvent, TelemetryLogger};
use axum::body::Bytes;
use axum::extract::{Path, State};
use axum::http::header::{ACCEPT, AUTHORIZATION, RETRY_AFTER, WWW_AUTHENTICATE};
use axum::http::{HeaderMap, HeaderName, HeaderValue, StatusCode, Uri};
use axum::response::sse::{Event, KeepAlive, Sse};
use axum::response::{IntoResponse, Response};
use axum::{Extension, Json, Router, routing::post};
use futures_util::stream::BoxStream;
use sace_mcp::ToolProfile;
use sace_mcp::tool_profiles::ParseToolProfileError;
use sace_mcp::tool_registry::{McpTool, ToolDescriptor, ToolRole};
use sace_model::sha256_hex;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::convert::Infallible;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};
use tokio::sync::{broadcast, mpsc};
use tokio_stream::StreamExt as _;
use tokio_stream::wrappers::{BroadcastStream, ReceiverStream};

/// Mount MCP Streamable HTTP routes (`POST`/`GET`/`DELETE /v1/repos/{repo}/mcp`).
pub fn routes() -> Router<AppState> {
    router::<AppState>()
}

/// [`routes`] with session ids signed by `signer` (the server's persisted `session.key`).
pub fn routes_with(signer: SessionSigner) -> Router<AppState> {
    router_with_table::<AppState>(Arc::new(SessionTable::with_signer(signer)))
}

/// Newest MCP protocol revision this transport speaks (Streamable HTTP).
pub const PROTOCOL_VERSION: &str = "2025-03-26";

/// Protocol revisions accepted from `initialize` (anything else negotiates down to ours).
const SUPPORTED_PROTOCOL_VERSIONS: [&str; 2] = [PROTOCOL_VERSION, "2024-11-05"];

/// Session header assigned on `initialize` and required on every later request.
pub const SESSION_HEADER: &str = "mcp-session-id";

/// Exactly-once retry header for `tools/call`.
pub const IDEMPOTENCY_HEADER: &str = "idempotency-key";

/// Live sessions kept across all repos; the oldest is evicted beyond this.
const MAX_SESSIONS: usize = 4096;

/// Live sessions one agent may hold (across repos); its oldest is evicted beyond this, and
/// every transaction the evicted session still held is aborted.
/// Sized for swarms of 150+ concurrent agents sharing one Bearer token (well under
/// `MAX_SESSIONS`).
pub const MAX_SESSIONS_PER_AGENT: usize = 512;

/// Default interval between `notifications/progress` (or `: keepalive`) events on a streamed
/// `tools/call` reply (see [`McpEnv::progress_interval`]).
pub const DEFAULT_PROGRESS_INTERVAL: Duration = Duration::from_secs(5);

/// Buffered SSE events of one streamed `tools/call` reply before ticks are dropped (a stalled
/// reader never delays the call itself).
const STREAM_BUFFER: usize = 16;

/// Remembered `Idempotency-Key` outcomes (FIFO eviction).
const MAX_IDEMPOTENCY_ENTRIES: usize = 4096;

/// Longest accepted `Idempotency-Key` value.
const MAX_IDEMPOTENCY_KEY_LEN: usize = 255;

/// Open-transaction ownership records kept (the oldest tx ids are forgotten beyond this).
const MAX_TX_OWNERS: usize = 65_536;

/// Sessions `DELETE`d in this process remembered as tombstones (oldest forgotten first).
const MAX_TERMINATED: usize = 65_536;

/// Per-session buffered notifications before a slow `GET` stream starts dropping (lagging).
const NOTIFY_BUFFER: usize = 256;

/// JSON-RPC error codes used by this transport (server-defined range `-32000..=-32099`).
pub mod rpc_code {
    pub const PARSE_ERROR: i64 = -32700;
    pub const INVALID_REQUEST: i64 = -32600;
    pub const METHOD_NOT_FOUND: i64 = -32601;
    pub const INVALID_PARAMS: i64 = -32602;
    pub const INTERNAL_ERROR: i64 = -32603;
    pub const UNAUTHORIZED: i64 = -32001;
    pub const SESSION_NOT_FOUND: i64 = -32002;
    pub const FORBIDDEN: i64 = -32003;
    pub const REPO_NOT_FOUND: i64 = -32004;
    pub const IDEMPOTENCY_CONFLICT: i64 = -32009;
    /// The tx's durable lease expired (or was reaped / aborted): HTTP `410 Gone`.
    pub const LEASE_EXPIRED: i64 = -32010;
    /// The tx is mid-commit; retry once that commit finishes: HTTP `409 Conflict`.
    pub const TX_BUSY: i64 = -32011;
    /// The repo's compiler pool queue is full: HTTP `429` + `Retry-After`.
    pub const OVERLOADED: i64 = -32029;
    /// The authenticated caller or repository policy forbids the write.
    pub const POLICY_DENIED: i64 = -32030;
    /// `sace-server proxy` only: the server's protocol or minor version differs from the
    /// proxy's, so the proxy refuses to forward calls until the MCP client restarts it.
    pub const PROXY_VERSION_MISMATCH: i64 = -32012;
    /// `sace-server proxy` only: neither a reply nor progress arrived within the call deadline.
    pub const PROXY_CALL_TIMEOUT: i64 = -32013;
}

/// HTTP status a single-message `POST` answers with for a backend JSON-RPC error `code`.
fn status_for_backend_code(code: i64) -> Option<StatusCode> {
    match code {
        rpc_code::LEASE_EXPIRED => Some(StatusCode::GONE),
        rpc_code::TX_BUSY => Some(StatusCode::CONFLICT),
        rpc_code::POLICY_DENIED => Some(StatusCode::FORBIDDEN),
        rpc_code::OVERLOADED => Some(StatusCode::TOO_MANY_REQUESTS),
        _ => None,
    }
}

/// Executes standard MCP JSON-RPC (`initialize`, `tools/call`, ...) against ONE repository,
/// e.g. a registry `RepoHandle` wrapping its `McpServer`, `ObjectStore` and adapter. Called from
/// a blocking thread: implementations may block on the store or the compiler adapter.
pub trait McpBackend: Send + Sync {
    /// Handle one message for warning-cursor session `session_key`; `None` for notifications.
    fn handle_jsonrpc(&self, session_key: &str, msg: &Value) -> Option<Value>;

    /// Dispatch with caller identity and grants supplied by the authenticated transport.
    fn handle_authenticated_jsonrpc(
        &self,
        session_key: &str,
        msg: &Value,
        _claims: &AgentClaims,
    ) -> Option<Value> {
        self.handle_jsonrpc(session_key, msg)
    }

    /// The durable `(agent, session)` binding of MCP tx `tx_id` (Model 20 `durableTxs` row),
    /// consulted when the transport's RAM ownership cache misses (e.g. after a restart).
    /// Default: the backend keeps none, so only RAM ownership applies.
    fn tx_binding(&self, _tx_id: u64) -> Option<TxBinding> {
        None
    }

    /// Open txs durably bound to `session_id` (aborted when the session is deleted).
    fn session_txs(&self, _session_id: &str) -> Vec<u64> {
        Vec::new()
    }

    /// The backend's crash-durable `Idempotency-Key` log. Default: none, so the transport keeps
    /// keys in RAM (a retry after a restart re-executes).
    fn idempotency_log(&self) -> Option<&dyn IdempotencyLog> {
        None
    }

    /// Hosted dispatch may retain an owned backend for an admitted deferred test.
    fn handle_hosted_jsonrpc(
        self: Arc<Self>,
        session_key: &str,
        msg: &Value,
        claims: &AgentClaims,
    ) -> Option<Value> {
        self.handle_authenticated_jsonrpc(session_key, msg, claims)
    }
}

/// A crash-durable `Idempotency-Key` log (Model 20 `idemLog`): a recorded reply survives a
/// server restart, so a retried `commit` is answered from it instead of executing twice.
pub trait IdempotencyLog: Send + Sync {
    /// Claim `key` of `agent_id` for a request with `fingerprint`.
    fn claim(&self, agent_id: &str, key: &str, fingerprint: &str) -> IdempotencyClaim;
    /// Record the final reply of a claimed key.
    fn finish(&self, agent_id: &str, key: &str, fingerprint: &str, reply: &Value);
    /// Drop a claim whose request produced no reply (so a retry executes).
    fn abandon(&self, agent_id: &str, key: &str, fingerprint: &str);
}

/// Lifecycle of a durably bound MCP tx, as the transport needs it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TxBindingState {
    /// Open (or mid-commit): calls of its owner proceed to the backend.
    Open,
    /// Committed or aborted: no longer an open transaction (403).
    Closed,
    /// Its lease lapsed: `410 Gone`, also after a restart.
    Expired,
}

/// Durable owner and state of one MCP tx, as the backend persisted it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TxBinding {
    pub agent_id: String,
    pub session_id: String,
    pub ref_name: String,
    pub state: TxBindingState,
}

/// Activity of one VERIFIED MCP session, handed to [`McpEnv::record_mcp_session`] for live-agent
/// display. It carries only the non-secret [`crate::session_token::session_tag`], never the
/// signed `Mcp-Session-Id`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct McpSessionSeen<'a> {
    pub repo_id: &'a str,
    /// Bearer-token identity.
    pub agent_id: &'a str,
    /// 12-hex SHA-256 prefix of the session id.
    pub session_tag: &'a str,
    /// Sanitized `clientInfo.name` from `initialize`, when known.
    pub client_name: Option<&'a str>,
    /// Validated `begin_tx` `agent_id` label naming this session; `None` for an ordinary
    /// request (which counts as one call).
    pub tx_label: Option<&'a str>,
    pub now_ms: u64,
}

/// What the transport needs from the server: Bearer-token verification and repo lookup.
pub trait McpEnv: Clone + Send + Sync + 'static {
    /// Claims of a valid, unrevoked Bearer token (`None` = 401).
    fn authenticate(&self, bearer_token: &str) -> Option<AgentClaims>;
    /// The repo's MCP backend (`None` = 404). Called only after the repo ACL check passed.
    fn repo_backend(&self, repo_id: &str) -> Option<Arc<dyn McpBackend>>;

    /// Same-branch presence for a transaction already authorized by the transport.
    fn active_tx_siblings(&self, _repo_id: &str, _tx_id: u64) -> Vec<Value> {
        Vec::new()
    }

    /// Fan a commit made over MCP out to the repo's event subscribers. `true` = published on a
    /// hub that [`McpEnv::repo_events`] streams (so `GET` listeners get it from there); `false`
    /// (default) = the transport notifies this repo's MCP sessions directly.
    fn publish_commit(
        &self,
        _repo_id: &str,
        _commit_id: &str,
        _agent_id: &str,
        _changed_symbols: Vec<String>,
    ) -> bool {
        false
    }

    /// Live repo events (commits from ANY transport / session) as MCP notifications, merged
    /// into every `GET` stream of the repo (default: none).
    fn repo_events(&self, _repo_id: &str) -> Option<BoxStream<'static, Value>> {
        None
    }

    /// Clock for request-duration metrics (default: no clock, durations read as 0).
    fn now_ms(&self) -> u64 {
        0
    }

    /// Record one executed `tools/call` (`response` = its `ToolResponse`, if any) for metrics.
    fn record_tool(&self, _tool: &str, _response: Option<&Value>, _elapsed_ms: u64) {}

    /// A verified MCP session made a request (`tx_label: None`) or named itself through
    /// `begin_tx` (`tx_label: Some`): display-only live-agent tracking (default: ignored).
    fn record_mcp_session(&self, _seen: &McpSessionSeen<'_>) {}

    /// Optional local workflow log for completed MCP tool calls.
    fn telemetry(&self) -> Option<&TelemetryLogger> {
        None
    }

    /// Interval between `notifications/progress` (or `: keepalive`) events while a streamed
    /// `tools/call` is still executing (default [`DEFAULT_PROGRESS_INTERVAL`]).
    fn progress_interval(&self) -> Duration {
        DEFAULT_PROGRESS_INTERVAL
    }

    /// Tool profile of requests without `?profile=` (default [`ToolProfile::Sgp`]: `tools/list`
    /// advertises only `sgp` and external `tools/call` refuses every other tool).
    fn tool_profile(&self) -> ToolProfile {
        ToolProfile::default()
    }
}

/// Minimum role a tool needs. Read-only graph queries need `Read`; anything that stages, commits
/// or moves refs, `export_pr` (using the registered repo root), and `run_tests` (in an ephemeral
/// sandbox projected from the agent's own tx or a ref) need `Commit`. The tx dry runs `diff_tx`
/// and `preview_tx` also need `Commit` and only accept the caller's own open tx. Tools accepting
/// caller-supplied host paths, running arbitrary processes, or touching GC (`export_git`, `sync_from_git`, `pull_from_git`, `slice_pr`,
/// `gc_sweep`, and every unknown tool) need `Admin`.
///
/// `pull_from_git` vs `POST /v1/repos/{repo}/git/pull` (`sace-server git pull`): the MCP tool takes
/// an arbitrary host `repo` path (and `export_git` / `slice_pr` write branches or directories at
/// caller-chosen host paths), so it stays `Admin`. The REST pull only ever fetches and syncs the
/// repo's REGISTERED `repo_root` with validated ref / remote names, so it needs just `Commit`.
/// Agents without `Admin` pull through REST, never by widening the MCP tool.
///
/// The role comes from the single exhaustive tool registry ([`sace_mcp::tool_registry`],
/// issue #215); an unregistered name fails closed (`Admin`).
pub fn required_role(tool: &str) -> Role {
    match ToolDescriptor::of(tool).required_role {
        ToolRole::Read => Role::Read,
        ToolRole::Commit => Role::Commit,
        ToolRole::Admin => Role::Admin,
    }
}

/// `sace-mcp` tool schemas visible to `role` (`tools/list` hides what the caller cannot call),
/// under the backwards-compatible [`ToolProfile::Full`].
#[must_use]
pub fn tools_for_role(role: Role) -> Vec<Value> {
    tools_for(role, ToolProfile::Full)
}

/// `tools/list` for `role` under `profile` (#72): the profile's allowlist intersected with what
/// `role` may call. `full` / `core` / `graph` only shrink the advertised list (hidden tools stay
/// callable by name, gated by [`required_role`]); under `sgp`, external `tools/call` also
/// refuses every tool but `sgp` ([`refuse_outside_profile`]), while the pipeline's own steps
/// keep their per-tool [`required_role`] checks.
#[must_use]
pub fn tools_for(role: Role, profile: ToolProfile) -> Vec<Value> {
    match sace_mcp::McpServer::tool_schemas_for(profile) {
        Value::Array(tools) => tools
            .into_iter()
            .filter(|tool| {
                tool.get("name")
                    .and_then(Value::as_str)
                    .is_some_and(|name| required_role(name) <= role)
            })
            .map(with_server_params)
            .collect(),
        _ => Vec::new(),
    }
}

/// Advertise the parameters this server adds on top of `sace-mcp` (`begin_tx.lease_ms`).
fn with_server_params(mut tool: Value) -> Value {
    if tool.get("name").and_then(Value::as_str) == Some("begin_tx")
        && let Some(props) = tool
            .pointer_mut("/inputSchema/properties")
            .and_then(Value::as_object_mut)
    {
        props.insert(
            "lease_ms".to_string(),
            json!({
                "type": "integer",
                "description": "Durable lease (ms, default: server --lease-ms). Every tx-scoped \
                    call renews it; once it lapses the tx is gone (410) and is reaped",
            }),
        );
    }
    tool
}

/// The tool profile of one `POST`: `?profile=sgp|full|core|graph` on the MCP URL (other query
/// parameters are ignored), else `default` (`serve --tool-profile` / `SACE_TOOL_PROFILE`, then
/// `sgp`).
fn query_tool_profile(
    query: Option<&str>,
    default: ToolProfile,
) -> Result<ToolProfile, ParseToolProfileError> {
    let explicit = query
        .into_iter()
        .flat_map(|q| q.split('&'))
        .find_map(|pair| pair.strip_prefix("profile="));
    explicit.map_or(Ok(default), str::parse)
}

/// Owner of a transaction opened through this transport.
#[derive(Debug, Clone, PartialEq, Eq)]
struct TxOwner {
    agent_id: String,
    session_id: String,
    ref_name: Option<String>,
}

/// One live MCP session.
#[derive(Debug)]
struct McpSession {
    agent_id: String,
    repo_id: String,
    notify: broadcast::Sender<Value>,
    /// Sanitized `clientInfo.name` sent on `initialize` (display only; RAM only, never part of
    /// the signed token, so a rehydrated session has none).
    client_name: Option<String>,
    /// Observed branch refs. The flag records whether SGP has already received its context.
    branches: BTreeMap<String, bool>,
    sgp_state: Arc<Mutex<sace_mcp::sgp_session::SgpSessionState>>,
}

/// Recorded state of one `Idempotency-Key`.
#[derive(Debug, Clone)]
enum IdempotencyEntry {
    InFlight { fingerprint: String },
    Done { fingerprint: String, reply: Value },
}

/// Outcome of claiming an `Idempotency-Key` for a new request.
#[derive(Debug)]
pub enum IdempotencyClaim {
    /// First use: execute, then record the reply.
    Fresh,
    /// Already executed with the same request: replay this reply.
    Replay(Value),
    /// The same key is executing right now (or its execution was cut short by a crash and is
    /// held until the record's retention lapses: never re-executed).
    InFlight,
    /// The key was used for a different request.
    Mismatch,
    /// The durable log could not be read or written (the request is not executed).
    Unavailable(String),
}

/// Why a presented `Mcp-Session-Id` was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SessionRefusal {
    /// Unknown or terminated (404: the client must re-`initialize`).
    NotFound,
    /// Belongs to another agent or another repo (403).
    Foreign,
}

/// `(repo_id, agent_id, idempotency key)`.
type IdempotencyScope = (String, String, String);

/// Mutable transport state (guarded by one mutex; every critical section is short and sync).
#[derive(Debug, Default)]
struct Tables {
    /// RAM cache of verified sessions (the tokens themselves are stateless).
    sessions: BTreeMap<String, McpSession>,
    session_order: VecDeque<String>,
    tx_owners: BTreeMap<(String, u64), TxOwner>,
    idempotency: BTreeMap<IdempotencyScope, IdempotencyEntry>,
    idempotency_order: VecDeque<IdempotencyScope>,
    /// Session ids ended by `DELETE` in this process: never rehydrated from their tokens.
    terminated: BTreeSet<String>,
    terminated_order: VecDeque<String>,
}

/// Sessions, transaction ownership and idempotency records shared by every MCP HTTP handler.
#[derive(Debug)]
pub struct SessionTable {
    tables: Mutex<Tables>,
    /// Mints and verifies the stateless `Mcp-Session-Id`s.
    signer: SessionSigner,
}

impl Default for SessionTable {
    fn default() -> Self {
        Self::new()
    }
}

impl SessionTable {
    /// A table over an ephemeral signing key (tests; sessions die with the process).
    pub fn new() -> Self {
        Self::with_signer(SessionSigner::ephemeral())
    }

    /// A table whose session ids are signed by `signer` (production: the key persisted in
    /// `{data_dir}/session.key`, so every session survives a restart).
    pub fn with_signer(signer: SessionSigner) -> Self {
        Self {
            tables: Mutex::new(Tables::default()),
            signer,
        }
    }

    fn lock(&self) -> MutexGuard<'_, Tables> {
        self.tables.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Number of cached sessions.
    pub fn session_count(&self) -> usize {
        self.lock().sessions.len()
    }

    /// Cached sessions of `agent_id` (all repos).
    pub fn agent_session_count(&self, agent_id: &str) -> usize {
        self.lock()
            .sessions
            .values()
            .filter(|s| s.agent_id == agent_id)
            .count()
    }

    /// Mint a stateless, HMAC-signed session id bound to `agent_id` and `repo_id` and cache it.
    fn create_session(
        &self,
        agent_id: &str,
        repo_id: &str,
        now_ms: u64,
        client_name: Option<String>,
    ) -> String {
        let session_id = self.signer.mint(repo_id, agent_id, now_ms);
        let mut t = self.lock();
        Self::cache_session(&mut t, &session_id, agent_id, repo_id);
        if let Some(session) = t.sessions.get_mut(&session_id) {
            session.client_name = client_name;
        }
        session_id
    }

    /// The display `clientInfo.name` cached for `session_id`, if any.
    fn session_client_name(&self, session_id: &str) -> Option<String> {
        self.lock()
            .sessions
            .get(session_id)
            .and_then(|s| s.client_name.clone())
    }

    /// Put a verified session in the RAM cache. Sessions evicted to make room (the oldest
    /// beyond [`MAX_SESSIONS`], and this agent's oldest beyond [`MAX_SESSIONS_PER_AGENT`]) only
    /// leave the cache: their tokens stay valid and their transactions stay open (durable and
    /// leased), so their next request simply rehydrates them.
    fn cache_session(t: &mut Tables, session_id: &str, agent_id: &str, repo_id: &str) {
        let own: Vec<String> = t
            .session_order
            .iter()
            .filter(|sid| t.sessions.get(*sid).is_some_and(|s| s.agent_id == agent_id))
            .cloned()
            .collect();
        let excess = (own.len() + 1).saturating_sub(MAX_SESSIONS_PER_AGENT);
        for oldest in own.into_iter().take(excess) {
            t.session_order.retain(|s| *s != oldest);
            t.sessions.remove(&oldest);
        }
        while t.sessions.len() >= MAX_SESSIONS {
            let Some(oldest) = t.session_order.pop_front() else {
                break;
            };
            t.sessions.remove(&oldest);
        }
        let (notify, _) = broadcast::channel(NOTIFY_BUFFER);
        t.sessions.insert(
            session_id.to_string(),
            McpSession {
                agent_id: agent_id.to_string(),
                repo_id: repo_id.to_string(),
                notify,
                client_name: None,
                branches: BTreeMap::new(),
                sgp_state: Arc::default(),
            },
        );
        t.session_order.push_back(session_id.to_string());
    }

    /// Accept `session_id` for `agent_id` on `repo_id`. A cached session is checked against its
    /// owner; an uncached one (server restart, eviction) is verified statelessly (constant-time
    /// HMAC) and, when it names exactly this agent and repo, rehydrated into the cache.
    fn check_session(
        &self,
        session_id: &str,
        agent_id: &str,
        repo_id: &str,
    ) -> Result<(), SessionRefusal> {
        let mut t = self.lock();
        if let Some(s) = t.sessions.get(session_id) {
            return if s.agent_id != agent_id || s.repo_id != repo_id {
                Err(SessionRefusal::Foreign)
            } else {
                Ok(())
            };
        }
        if t.terminated.contains(session_id) {
            return Err(SessionRefusal::NotFound);
        }
        // Tampered, forged or signed under another key: unknown session.
        let Ok(claims) = self.signer.verify(session_id) else {
            return Err(SessionRefusal::NotFound);
        };
        if claims.agent_id != agent_id || claims.repo_id != repo_id {
            return Err(SessionRefusal::Foreign);
        }
        Self::cache_session(&mut t, session_id, agent_id, repo_id);
        Ok(())
    }

    /// Terminate a session (tombstoned in this process, so its token is not rehydrated); returns
    /// the `(repo_id, tx_id)`s it is known to hold open.
    fn terminate(&self, session_id: &str) -> Vec<(String, u64)> {
        let mut t = self.lock();
        t.session_order.retain(|s| s != session_id);
        t.sessions.remove(session_id);
        if t.terminated.insert(session_id.to_string()) {
            t.terminated_order.push_back(session_id.to_string());
        }
        while t.terminated.len() > MAX_TERMINATED {
            let Some(oldest) = t.terminated_order.pop_front() else {
                break;
            };
            t.terminated.remove(&oldest);
        }
        let held: Vec<(String, u64)> = t
            .tx_owners
            .iter()
            .filter(|(_, owner)| owner.session_id == session_id)
            .map(|(key, _)| key.clone())
            .collect();
        for key in &held {
            t.tx_owners.remove(key);
        }
        held
    }

    fn subscribe(&self, session_id: &str) -> Option<broadcast::Receiver<Value>> {
        self.lock()
            .sessions
            .get(session_id)
            .map(|s| s.notify.subscribe())
    }

    fn notify_session(&self, session_id: &str, notification: &Value) {
        if let Some(s) = self.lock().sessions.get(session_id) {
            // No open GET stream is fine: notifications are best-effort.
            let _ = s.notify.send(notification.clone());
        }
    }

    fn notify_repo(&self, repo_id: &str, notification: &Value) {
        for s in self.lock().sessions.values() {
            if s.repo_id == repo_id {
                let _ = s.notify.send(notification.clone());
            }
        }
    }

    fn record_tx(
        &self,
        repo_id: &str,
        tx_id: u64,
        agent_id: &str,
        session_id: &str,
        ref_name: Option<&str>,
    ) {
        let mut t = self.lock();
        while t.tx_owners.len() >= MAX_TX_OWNERS {
            if t.tx_owners.pop_first().is_none() {
                break;
            }
        }
        let key = (repo_id.to_string(), tx_id);
        let ref_name = ref_name
            .map(str::to_owned)
            .or_else(|| t.tx_owners.get(&key)?.ref_name.clone());
        t.tx_owners.insert(
            key,
            TxOwner {
                agent_id: agent_id.to_string(),
                session_id: session_id.to_string(),
                ref_name,
            },
        );
    }

    fn release_tx(&self, repo_id: &str, tx_id: u64) {
        self.lock().tx_owners.remove(&(repo_id.to_string(), tx_id));
    }

    /// The cached `(agent, session)` owner of `tx_id` on `repo_id`, if any.
    fn tx_owner(&self, repo_id: &str, tx_id: u64) -> Option<TxOwner> {
        self.lock()
            .tx_owners
            .get(&(repo_id.to_string(), tx_id))
            .cloned()
    }

    fn claim_idempotent(&self, scope: &IdempotencyScope, fingerprint: &str) -> IdempotencyClaim {
        let mut t = self.lock();
        match t.idempotency.get(scope) {
            Some(IdempotencyEntry::Done {
                fingerprint: seen,
                reply,
            }) => {
                if seen == fingerprint {
                    IdempotencyClaim::Replay(reply.clone())
                } else {
                    IdempotencyClaim::Mismatch
                }
            }
            Some(IdempotencyEntry::InFlight { fingerprint: seen }) => {
                if seen == fingerprint {
                    IdempotencyClaim::InFlight
                } else {
                    IdempotencyClaim::Mismatch
                }
            }
            None => {
                while t.idempotency.len() >= MAX_IDEMPOTENCY_ENTRIES {
                    let Some(oldest) = t.idempotency_order.pop_front() else {
                        break;
                    };
                    t.idempotency.remove(&oldest);
                }
                t.idempotency.insert(
                    scope.clone(),
                    IdempotencyEntry::InFlight {
                        fingerprint: fingerprint.to_string(),
                    },
                );
                t.idempotency_order.push_back(scope.clone());
                IdempotencyClaim::Fresh
            }
        }
    }

    fn finish_idempotent(&self, scope: &IdempotencyScope, fingerprint: &str, reply: &Value) {
        let mut t = self.lock();
        if !t.idempotency.contains_key(scope) {
            t.idempotency_order.push_back(scope.clone());
        }
        t.idempotency.insert(
            scope.clone(),
            IdempotencyEntry::Done {
                fingerprint: fingerprint.to_string(),
                reply: reply.clone(),
            },
        );
    }

    /// Forget an in-flight key whose execution failed before producing a reply (retry allowed).
    fn abandon_idempotent(&self, scope: &IdempotencyScope) {
        let mut t = self.lock();
        t.idempotency.remove(scope);
        t.idempotency_order.retain(|s| s != scope);
    }
}

/// JSON-RPC success envelope.
fn rpc_result(id: Value, result: Value) -> Value {
    let mut msg = Map::new();
    msg.insert("jsonrpc".to_string(), Value::from("2.0"));
    msg.insert("id".to_string(), id);
    msg.insert("result".to_string(), result);
    Value::Object(msg)
}

/// JSON-RPC error envelope.
pub(crate) fn rpc_error(id: Value, code: i64, message: impl Into<String>) -> Value {
    let mut msg = Map::new();
    msg.insert("jsonrpc".to_string(), Value::from("2.0"));
    msg.insert("id".to_string(), id);
    msg.insert(
        "error".to_string(),
        json!({ "code": code, "message": message.into() }),
    );
    Value::Object(msg)
}

/// HTTP error carrying a JSON-RPC error body (`id: null`).
fn http_error(status: StatusCode, code: i64, message: impl Into<String>) -> Response {
    let mut resp = (status, Json(rpc_error(Value::Null, code, message))).into_response();
    resp.extensions_mut().insert(RpcErrorCode(code));
    if status == StatusCode::UNAUTHORIZED {
        resp.headers_mut().insert(
            WWW_AUTHENTICATE,
            HeaderValue::from_static("Bearer realm=\"sace\""),
        );
    }
    resp
}

/// Bearer secret from `Authorization: Bearer <token>` (scheme case-insensitive).
fn bearer_token(headers: &HeaderMap) -> Option<&str> {
    let raw = headers.get(AUTHORIZATION)?.to_str().ok()?.trim();
    let (scheme, token) = raw.split_once(' ')?;
    let token = token.trim();
    (scheme.eq_ignore_ascii_case("bearer") && !token.is_empty()).then_some(token)
}

/// Authenticate the caller (401), enforce the repo ACL (403), then resolve the repo (404).
async fn authorize<E: McpEnv>(
    env: &E,
    headers: &HeaderMap,
    repo_id: &str,
) -> Result<(AgentClaims, Arc<dyn McpBackend>), Box<Response>> {
    let Some(token) = bearer_token(headers) else {
        return Err(Box::new(http_error(
            StatusCode::UNAUTHORIZED,
            rpc_code::UNAUTHORIZED,
            "missing `Authorization: Bearer <token>`",
        )));
    };
    let Some(claims) = env.authenticate(token) else {
        return Err(Box::new(http_error(
            StatusCode::UNAUTHORIZED,
            rpc_code::UNAUTHORIZED,
            "invalid or revoked Bearer token",
        )));
    };
    // Every role includes `Read`: this is the repo ACL check; tools re-check their own role.
    if !claims.can_access(repo_id, Role::Read) {
        return Err(Box::new(http_error(
            StatusCode::FORBIDDEN,
            rpc_code::FORBIDDEN,
            format!(
                "agent `{}` is not allowed on repo `{repo_id}`",
                claims.agent_id
            ),
        )));
    }
    let backend = {
        let env = env.clone();
        let started = request_log::now();
        let lookup_repo_id = repo_id.to_string();
        let result = tokio::task::spawn_blocking(move || env.repo_backend(&lookup_repo_id)).await;
        log_wait(repo_id, "repo_open", started);
        result.map_err(|e| {
            Box::new(http_error(
                StatusCode::INTERNAL_SERVER_ERROR,
                rpc_code::INTERNAL_ERROR,
                format!("repo open task failed: {e}"),
            ))
        })?
    };
    let Some(backend) = backend else {
        return Err(Box::new(http_error(
            StatusCode::NOT_FOUND,
            rpc_code::REPO_NOT_FOUND,
            format!("unknown repo `{repo_id}`"),
        )));
    };
    Ok((claims, backend))
}

/// How a `POST` reply is framed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReplyFormat {
    Json,
    EventStream,
}

/// Every `Accept` value, lower-cased and comma-joined.
fn accept_list(headers: &HeaderMap) -> String {
    headers
        .get_all(ACCEPT)
        .iter()
        .filter_map(|v| v.to_str().ok())
        .collect::<Vec<_>>()
        .join(",")
        .to_ascii_lowercase()
}

/// JSON when the client accepts it (or sends no `Accept`), else SSE when it accepts
/// `text/event-stream`; `None` = 406.
fn reply_format(headers: &HeaderMap) -> Option<ReplyFormat> {
    let accept = accept_list(headers);
    if accept.trim().is_empty()
        || accept.contains("application/json")
        || accept.contains("application/*")
        || accept.contains("*/*")
    {
        Some(ReplyFormat::Json)
    } else if accept.contains("text/event-stream") {
        Some(ReplyFormat::EventStream)
    } else {
        None
    }
}

/// The presented `Mcp-Session-Id`, if any.
fn session_header(headers: &HeaderMap) -> Option<String> {
    headers
        .get(SESSION_HEADER)
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToString::to_string)
}

/// Validate the presented session against the caller (400 / 404 / 403).
fn require_session(
    table: &SessionTable,
    headers: &HeaderMap,
    claims: &AgentClaims,
    repo_id: &str,
) -> Result<String, Box<Response>> {
    let Some(session_id) = session_header(headers) else {
        return Err(Box::new(http_error(
            StatusCode::BAD_REQUEST,
            rpc_code::INVALID_REQUEST,
            "missing `Mcp-Session-Id` header (call `initialize` first)",
        )));
    };
    match table.check_session(&session_id, &claims.agent_id, repo_id) {
        Ok(()) => Ok(session_id),
        Err(SessionRefusal::NotFound) => Err(Box::new(http_error(
            StatusCode::NOT_FOUND,
            rpc_code::SESSION_NOT_FOUND,
            "unknown or terminated MCP session; re-`initialize`",
        ))),
        Err(SessionRefusal::Foreign) => Err(Box::new(http_error(
            StatusCode::FORBIDDEN,
            rpc_code::FORBIDDEN,
            "MCP session belongs to another agent or repo",
        ))),
    }
}

/// The `Idempotency-Key` (visible ASCII, at most [`MAX_IDEMPOTENCY_KEY_LEN`] bytes).
fn idempotency_key(headers: &HeaderMap) -> Result<Option<String>, Box<Response>> {
    let Some(raw) = headers.get(IDEMPOTENCY_HEADER) else {
        return Ok(None);
    };
    match raw.to_str() {
        Ok(key)
            if !key.is_empty()
                && key.len() <= MAX_IDEMPOTENCY_KEY_LEN
                && key.bytes().all(|b| b.is_ascii_graphic()) =>
        {
            Ok(Some(key.to_string()))
        }
        _ => Err(Box::new(http_error(
            StatusCode::BAD_REQUEST,
            rpc_code::INVALID_REQUEST,
            format!("`Idempotency-Key` must be 1..={MAX_IDEMPOTENCY_KEY_LEN} visible ASCII bytes"),
        ))),
    }
}

/// Attach `Mcp-Session-Id` to a response.
fn with_session_header(mut resp: Response, session_id: &str) -> Response {
    if let Ok(value) = HeaderValue::from_str(session_id) {
        resp.headers_mut()
            .insert(HeaderName::from_static(SESSION_HEADER), value);
    }
    resp
}

/// Per-request context shared by every message of one `POST`.
#[derive(Clone)]
struct CallCtx<E> {
    env: E,
    claims: AgentClaims,
    repo_id: String,
    session_id: String,
    /// Non-secret [`crate::session_token::session_tag`] of `session_id` (telemetry, `/v1/status`).
    session_tag: String,
    /// Sanitized `clientInfo.name` the session sent on `initialize`, when cached.
    client_name: Option<String>,
    backend: Arc<dyn McpBackend>,
    table: Arc<SessionTable>,
    idempotency_key: Option<String>,
    /// Raw JSON bytes for single calls. Batch members are measured individually.
    single_request_bytes: Option<usize>,
    /// Tool profile of this request (`?profile=`, else [`McpEnv::tool_profile`]): what
    /// `tools/list` advertises and, under `sgp`, which external `tools/call` is accepted.
    tool_profile: ToolProfile,
}

/// This request's verified session as [`McpEnv::record_mcp_session`] sees it.
fn session_seen<'a, E: McpEnv>(
    ctx: &'a CallCtx<E>,
    tx_label: Option<&'a str>,
) -> McpSessionSeen<'a> {
    McpSessionSeen {
        repo_id: &ctx.repo_id,
        agent_id: &ctx.claims.agent_id,
        session_tag: &ctx.session_tag,
        client_name: ctx.client_name.as_deref(),
        tx_label,
        now_ms: ctx.env.now_ms(),
    }
}

/// Result of dispatching one inbound JSON-RPC message.
#[derive(Debug)]
enum Dispatch {
    /// Notification or client response: nothing to send back.
    NoReply,
    /// A JSON-RPC response (success or protocol-level error) sent with the batch status.
    Reply(Value),
    /// A refused request: its status becomes the HTTP status of a single-message `POST`.
    Refused(StatusCode, Value),
}

fn rpc_labels(msg: &Value) -> (&'static str, Option<&'static str>) {
    // Unknown client-supplied strings can contain arbitrary data. Only log protocol names.
    let method = match msg.get("method").and_then(Value::as_str) {
        Some("initialize") => "initialize",
        Some("ping") => "ping",
        Some("tools/list") => "tools/list",
        Some("tools/call") => "tools/call",
        Some("notifications/initialized") => "notifications/initialized",
        Some("notifications/cancelled") => "notifications/cancelled",
        Some(_) => "unknown",
        None => "missing",
    };
    let tool = msg
        .pointer("/params/name")
        .and_then(Value::as_str)
        .and_then(McpTool::from_name)
        .map(McpTool::name);
    (method, tool)
}

fn log_rpc(
    repo: &str,
    (method, tool): (&'static str, Option<&'static str>),
    outcome: &Dispatch,
    started: Instant,
    streamed: bool,
) {
    let (status, reply) = match outcome {
        Dispatch::NoReply => (StatusCode::ACCEPTED, None),
        Dispatch::Reply(reply) => (StatusCode::OK, Some(reply)),
        Dispatch::Refused(status, reply) => {
            (if streamed { StatusCode::OK } else { *status }, Some(reply))
        }
    };
    RequestLog {
        transport: "mcp",
        method,
        tool,
        repo: Some(repo),
        status,
        error: reply.and_then(|reply| reply.pointer("/error/code")?.as_i64()),
        rest_error: None,
        tool_error: reply
            .is_some_and(|reply| reply.pointer("/result/isError") == Some(&Value::Bool(true))),
    }
    .finish(started);
}

/// Run a JSON-RPC message on the repo backend off the async runtime.
async fn run_backend(
    backend: Arc<dyn McpBackend>,
    session_id: String,
    msg: Value,
    claims: AgentClaims,
) -> Option<Value> {
    tokio::task::spawn_blocking(move || {
        backend.handle_authenticated_jsonrpc(&session_id, &msg, &claims)
    })
    .await
    .ok()
    .flatten()
}

/// The `ToolResponse` (`{ok, warnings, result}`) inside a backend `tools/call` reply.
pub(crate) fn tool_response(reply: &Value) -> Option<Value> {
    let text = reply
        .get("result")?
        .get("content")?
        .get(0)?
        .get("text")?
        .as_str()?;
    serde_json::from_str(text).ok()
}

/// MCP `notifications/message` carrying an SACE event.
fn sace_notification(level: &str, data: Value) -> Value {
    let mut params = Map::new();
    params.insert("level".to_string(), Value::from(level));
    params.insert("logger".to_string(), Value::from("sace"));
    params.insert("data".to_string(), data);
    json!({
        "jsonrpc": "2.0",
        "method": "notifications/message",
        "params": Value::Object(params),
    })
}

/// `initialize`: negotiate the protocol revision and register the authenticated agent as the
/// backend session's default commit author (the client's `clientInfo.name` is ignored).
async fn initialize<E>(ctx: &CallCtx<E>, id: Value, params: &Value) -> Value {
    let requested = params
        .get("protocolVersion")
        .and_then(Value::as_str)
        .unwrap_or(PROTOCOL_VERSION);
    let negotiated = if SUPPORTED_PROTOCOL_VERSIONS.contains(&requested) {
        requested
    } else {
        PROTOCOL_VERSION
    };
    let backend_init = json!({
        "jsonrpc": "2.0",
        "id": 0,
        "method": "initialize",
        "params": {
            "protocolVersion": negotiated,
            "capabilities": {},
            "clientInfo": { "name": ctx.claims.agent_id, "version": "sace-server" },
        },
    });
    let _ = run_backend(
        ctx.backend.clone(),
        ctx.session_id.clone(),
        backend_init,
        ctx.claims.clone(),
    )
    .await;
    let config_request = json!({
        "jsonrpc": "2.0",
        "id": 0,
        "method": "tools/call",
        "params": {
            "name": "read_container",
            "arguments": {
                "path": sace_mcp::repo_config::CONFIG_PATH, "ref": "main", "bodies": true,
            },
        },
    });
    let config = run_backend(
        ctx.backend.clone(),
        ctx.session_id.clone(),
        config_request,
        ctx.claims.clone(),
    )
    .await
    .as_ref()
    .and_then(tool_response)
    .and_then(|response| {
        let text = response["result"]["files"][sace_mcp::repo_config::CONFIG_PATH].as_str()?;
        sace_mcp::repo_config::ParsedRepoConfig::parse(text).ok()
    });
    let session_count = ctx
        .table
        .lock()
        .sessions
        .values()
        .filter(|session| session.repo_id == ctx.repo_id)
        .count();
    let instructions = bootstrap_instructions(
        ctx.tool_profile,
        &ctx.repo_id,
        &ctx.claims,
        session_count,
        config.as_ref(),
    );
    rpc_result(
        id,
        json!({
            "protocolVersion": negotiated,
            "capabilities": { "tools": { "listChanged": false } },
            "serverInfo": { "name": "sace-server", "version": env!("CARGO_PKG_VERSION") },
            "_meta": {
                (META_SACE_PROTOCOL): SACE_PROTOCOL_VERSION,
                (META_SACE_BUILD): env!("CARGO_PKG_VERSION"),
            },
            "instructions": instructions,
        }),
    )
}

/// Record tx ownership and emit notifications after a backend `tools/call`.
fn after_tool_call<E: McpEnv>(ctx: &CallCtx<E>, tool: &str, args: &Value, response: &Value) {
    let ok = response.get("ok").and_then(Value::as_bool).unwrap_or(false);
    let result = response.get("result").cloned().unwrap_or(Value::Null);
    if tool == "apply_edits"
        && result["tx_alive"].as_bool() == Some(true)
        && let Some(tx_id) = result["tx_id"].as_u64()
    {
        ctx.table.record_tx(
            &ctx.repo_id,
            tx_id,
            &ctx.claims.agent_id,
            &ctx.session_id,
            args["ref"]
                .as_str()
                .or_else(|| args["tx_id"].is_null().then_some("main")),
        );
    }
    if ok {
        match tool {
            "begin_tx" => {
                if let Some(tx_id) = result.get("tx_id").and_then(Value::as_u64) {
                    ctx.table.record_tx(
                        &ctx.repo_id,
                        tx_id,
                        &ctx.claims.agent_id,
                        &ctx.session_id,
                        Some(args["ref"].as_str().unwrap_or("main")),
                    );
                }
                // `prepare_tool_call` forwards only a validated label.
                if let Some(label) = args.get("display_sub_agent").and_then(Value::as_str) {
                    ctx.env.record_mcp_session(&session_seen(ctx, Some(label)));
                }
            }
            "commit" | "abort" => {
                if let Some(tx_id) = args.get("tx_id").and_then(Value::as_u64) {
                    ctx.table.release_tx(&ctx.repo_id, tx_id);
                }
            }
            _ => {}
        }
        if matches!(tool, "commit" | "apply_edits" | "merge_branches")
            && let Some(commit_id) = result.get("commit_id").and_then(Value::as_str)
        {
            let changed: Vec<String> = result
                .get("written_symbols")
                .and_then(Value::as_array)
                .map(|ids| {
                    ids.iter()
                        .filter_map(Value::as_str)
                        .map(ToString::to_string)
                        .collect()
                })
                .unwrap_or_default();
            let via_hub =
                ctx.env
                    .publish_commit(&ctx.repo_id, commit_id, &ctx.claims.agent_id, changed);
            // With a hub, every `GET` stream already merges the repo's live events: notifying
            // here too would deliver each commit twice.
            if !via_hub {
                ctx.table.notify_repo(
                &ctx.repo_id,
                &sace_notification(
                    "info",
                    json!({
                        "kind": "commit",
                        "repo_id": ctx.repo_id,
                        "agent_id": ctx.claims.agent_id,
                        "tool": tool,
                        "commit_id": commit_id,
                        "snapshot_id": result.get("snapshot_id").cloned().unwrap_or(Value::Null),
                    }),
                ),
            );
            }
        }
    }
    let shown = response
        .get("warnings")
        .and_then(|w| w.get("shown"))
        .and_then(Value::as_array)
        .filter(|items| !items.is_empty());
    if let Some(shown) = shown {
        ctx.table.notify_session(
            &ctx.session_id,
            &sace_notification(
                "warning",
                json!({
                    "kind": "stale_contracts",
                    "repo_id": ctx.repo_id,
                    "tool": tool,
                    "warnings": shown,
                }),
            ),
        );
    }
}

/// A `tools/call` that passed every pre-execution check and holds its idempotency claim.
struct PreparedCall {
    tool: String,
    args: Value,
    /// The `Idempotency-Key` claim, if the call sent one: released if this call is dropped
    /// unsettled.
    claim: Option<ClaimGuard>,
    /// The JSON-RPC message the backend executes.
    msg: Value,
    started_ms: u64,
    metric: Option<MetricEvent>,
}

/// The `Idempotency-Key` claim a [`PreparedCall`] holds (#284). [`finish_tool_call`] settles
/// it explicitly. If it is dropped unsettled (a panic, an early return or a cancelled task
/// between [`prepare_tool_call`] and [`finish_tool_call`]), it is ABANDONED, so a retry
/// executes instead of meeting a key stuck `InFlight` (409) until the retention prune.
struct ClaimGuard {
    scope: IdempotencyScope,
    fingerprint: String,
    backend: Arc<dyn McpBackend>,
    table: Arc<SessionTable>,
    settled: bool,
}

impl ClaimGuard {
    fn new(
        backend: Arc<dyn McpBackend>,
        table: Arc<SessionTable>,
        scope: IdempotencyScope,
        fingerprint: String,
    ) -> Self {
        Self {
            scope,
            fingerprint,
            backend,
            table,
            settled: false,
        }
    }

    /// Record the final `reply` (durable log, else RAM): a retry replays it.
    fn finish(mut self, reply: &Value) {
        match self.backend.idempotency_log() {
            Some(log) => log.finish(
                &self.scope.1,
                &durable_idempotency_key(&self.scope),
                &self.fingerprint,
                reply,
            ),
            None => self
                .table
                .finish_idempotent(&self.scope, &self.fingerprint, reply),
        }
        self.settled = true;
    }

    /// Drop the claim (no final reply was produced): a retry must execute.
    fn abandon(mut self) {
        self.release();
        self.settled = true;
    }

    fn release(&self) {
        match self.backend.idempotency_log() {
            Some(log) => log.abandon(
                &self.scope.1,
                &durable_idempotency_key(&self.scope),
                &self.fingerprint,
            ),
            None => self.table.abandon_idempotent(&self.scope),
        }
    }
}

impl Drop for ClaimGuard {
    fn drop(&mut self) {
        if !self.settled {
            self.release();
        }
    }
}

/// Claim `scope` in the backend's durable log when it keeps one (a retry after a restart still
/// replays), else in the transport's RAM table.
fn claim_idempotent<E>(
    ctx: &CallCtx<E>,
    scope: &IdempotencyScope,
    fingerprint: &str,
) -> IdempotencyClaim {
    match ctx.backend.idempotency_log() {
        Some(log) => log.claim(&scope.1, &durable_idempotency_key(scope), fingerprint),
        None => ctx.table.claim_idempotent(scope, fingerprint),
    }
}

/// Key of `scope` in the backend's durable log (namespaced away from REST `Idempotency-Key`s).
fn durable_idempotency_key(scope: &IdempotencyScope) -> String {
    format!("mcp\u{1f}{}", scope.2)
}

/// Ownership check of `tx_id` (Model 20 `owns`): the tx must be bound to BOTH the caller's
/// agent AND its session, never the agent alone (several sessions may share one Bearer token).
/// The RAM cache answers first; on a miss (server restart, cache eviction) the backend's durable
/// binding decides, ownership before state, and an open binding is re-cached.
fn tx_access<E>(ctx: &CallCtx<E>, tx_id: u64) -> TxAccess {
    let agent = ctx.claims.agent_id.as_str();
    let session = ctx.session_id.as_str();
    if let Some(owner) = ctx.table.tx_owner(&ctx.repo_id, tx_id) {
        return if owner.agent_id == agent && owner.session_id == session {
            TxAccess::Owned
        } else {
            TxAccess::Refused
        };
    }
    match ctx.backend.tx_binding(tx_id) {
        Some(b) if b.agent_id == agent && b.session_id == session => match b.state {
            TxBindingState::Open => {
                ctx.table
                    .record_tx(&ctx.repo_id, tx_id, agent, session, Some(&b.ref_name));
                TxAccess::Owned
            }
            TxBindingState::Expired => TxAccess::Expired,
            TxBindingState::Closed => TxAccess::Refused,
        },
        _ => TxAccess::Refused,
    }
}

/// How the caller's `(agent, session)` relates to a `tx_id` it names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TxAccess {
    /// An open tx of exactly this session.
    Owned,
    /// This session's tx, but its lease lapsed (`410 Gone`).
    Expired,
    /// Another session's tx (even of the SAME Bearer agent), closed, or unknown (`403`).
    Refused,
}

/// `tools/call` pre-execution checks: params, RBAC, identity pinning, the idempotency claim and
/// tx ownership. `Err` is the final answer (a refusal or an idempotent replay).
fn prepare_tool_call<E: McpEnv>(
    ctx: &CallCtx<E>,
    id: Value,
    params: &Value,
    idempotency_key: Option<&str>,
) -> Result<PreparedCall, Dispatch> {
    let Some(tool) = params.get("name").and_then(Value::as_str) else {
        return Err(Dispatch::Reply(rpc_error(
            id,
            rpc_code::INVALID_PARAMS,
            "`tools/call` requires `params.name`",
        )));
    };
    let mut args = match params.get("arguments") {
        None | Some(Value::Null) => Map::new(),
        Some(Value::Object(map)) => map.clone(),
        Some(_) => {
            return Err(Dispatch::Reply(rpc_error(
                id,
                rpc_code::INVALID_PARAMS,
                "`params.arguments` must be an object",
            )));
        }
    };
    let needed = required_role(tool);
    if ctx.claims.role < needed {
        return Err(Dispatch::Refused(
            StatusCode::FORBIDDEN,
            rpc_error(
                id,
                rpc_code::FORBIDDEN,
                format!(
                    "tool `{tool}` requires role {needed:?}; agent `{}` has {:?}",
                    ctx.claims.agent_id, ctx.claims.role
                ),
            ),
        ));
    }
    // Only the HTTP boundary may forward a display label to the backend.
    args.remove("display_sub_agent");
    if tool == "begin_tx"
        && let Some(sub_agent) = args.get("agent_id").and_then(Value::as_str)
        && crate::status_ui::StatusRuntime::valid_sub_agent(&ctx.claims.agent_id, sub_agent)
    {
        args.insert("display_sub_agent".to_owned(), Value::from(sub_agent));
    }
    if matches!(tool, "begin_tx" | "apply_edits") {
        // Commit authorship and lease ownership use the authenticated identity.
        args.insert(
            "agent_id".to_string(),
            Value::String(ctx.claims.agent_id.clone()),
        );
    }
    let args = Value::Object(args);
    // The caller's full authorization is part of the fingerprint: a token with fewer
    // permissions (a lower role, OR the same role with a narrower path scope or no protected
    // grant) can never replay a reply recorded for a wider token's `Idempotency-Key` (#215).
    let fingerprint_input = json!({
        "name": tool,
        "arguments": args,
        "role": ctx.claims.role,
        "allow_paths": ctx.claims.allow_paths,
        "deny_paths": ctx.claims.deny_paths,
        "allow_protected": ctx.claims.allow_protected,
    });
    let fingerprint = sha256_hex(fingerprint_input.to_string().as_bytes());
    // Model 20: an `Idempotency-Key` is scoped to the session that sent it, so another session of
    // the same Bearer agent can never replay (or collide with) this session's replies.
    let scope = idempotency_key.map(|key| {
        (
            ctx.repo_id.clone(),
            ctx.claims.agent_id.clone(),
            format!("{}\u{1f}{key}", ctx.session_id),
        )
    });
    if let Some(scope) = &scope {
        match claim_idempotent(ctx, scope, &fingerprint) {
            IdempotencyClaim::Unavailable(e) => {
                return Err(Dispatch::Refused(
                    StatusCode::SERVICE_UNAVAILABLE,
                    rpc_error(
                        id,
                        rpc_code::INTERNAL_ERROR,
                        format!("idempotency log unavailable, request not executed: {e}"),
                    ),
                ));
            }
            IdempotencyClaim::Fresh => {}
            IdempotencyClaim::Replay(mut reply) => {
                if let Some(obj) = reply.as_object_mut() {
                    obj.insert("id".to_string(), id);
                }
                // A replayed refusal keeps its HTTP status (e.g. `410 Gone` for an expired
                // lease), exactly as the original answer had it.
                let refused = reply
                    .pointer("/error/code")
                    .and_then(Value::as_i64)
                    .and_then(status_for_backend_code);
                return Err(match refused {
                    Some(status) => Dispatch::Refused(status, reply),
                    None => Dispatch::Reply(reply),
                });
            }
            IdempotencyClaim::InFlight => {
                return Err(Dispatch::Refused(
                    StatusCode::CONFLICT,
                    rpc_error(
                        id,
                        rpc_code::IDEMPOTENCY_CONFLICT,
                        "a request with this `Idempotency-Key` is still executing",
                    ),
                ));
            }
            IdempotencyClaim::Mismatch => {
                return Err(Dispatch::Refused(
                    StatusCode::UNPROCESSABLE_ENTITY,
                    rpc_error(
                        id,
                        rpc_code::IDEMPOTENCY_CONFLICT,
                        "`Idempotency-Key` was already used for a different request",
                    ),
                ));
            }
        }
    }
    // From here on every early return (or panic) releases the fresh claim.
    let claim = scope.map(|scope| {
        ClaimGuard::new(
            Arc::clone(&ctx.backend),
            Arc::clone(&ctx.table),
            scope,
            fingerprint,
        )
    });
    // Ownership is checked after the idempotency lookup: a replayed `commit` must return its
    // recorded reply even though the original call already released the tx.
    let tx = if tool == "sgp" {
        args.pointer("/tx/tx_id")
    } else {
        args.get("tx_id")
    };
    if let Some(tx) = tx {
        let refusal = match tx.as_u64() {
            None => Some(Dispatch::Reply(rpc_error(
                id.clone(),
                rpc_code::INVALID_PARAMS,
                "`tx_id` must be a non-negative integer",
            ))),
            Some(tx_id) => match tx_access(ctx, tx_id) {
                TxAccess::Owned => None,
                TxAccess::Expired => Some(Dispatch::Refused(
                    StatusCode::GONE,
                    rpc_error(
                        id.clone(),
                        rpc_code::LEASE_EXPIRED,
                        format!(
                            "tx {tx_id} lease expired: the transaction is gone; begin_tx again"
                        ),
                    ),
                )),
                TxAccess::Refused => Some(Dispatch::Refused(
                    StatusCode::FORBIDDEN,
                    rpc_error(
                        id.clone(),
                        rpc_code::FORBIDDEN,
                        format!(
                            "tx {tx_id} is not an open transaction of this MCP session (agent `{}`)",
                            ctx.claims.agent_id
                        ),
                    ),
                )),
            },
        };
        if let Some(refusal) = refusal {
            if let Some(claim) = claim {
                claim.abandon();
            }
            return Err(refusal);
        }
    }
    let msg = json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": "tools/call",
        "params": { "name": tool, "arguments": args },
    });
    Ok(PreparedCall {
        tool: tool.to_string(),
        args,
        claim,
        msg,
        started_ms: ctx.env.now_ms(),
        metric: None,
    })
}

/// The external `sgp`-profile boundary: under [`ToolProfile::Sgp`], refuse a `tools/call` of
/// any tool but `sgp` (`403` / `-32003`). Only external calls pass through here
/// ([`prepare_measured_call`]); the pipeline's own steps ([`run_sgp_step`]) dispatch canonical
/// tools directly.
fn refuse_outside_profile<E: McpEnv>(
    ctx: &CallCtx<E>,
    id: &Value,
    params: &Value,
) -> Option<Dispatch> {
    let name = params.get("name").and_then(Value::as_str)?;
    (ctx.tool_profile == ToolProfile::Sgp && name != "sgp").then(|| {
        Dispatch::Refused(
            StatusCode::FORBIDDEN,
            rpc_error(
                id.clone(),
                rpc_code::FORBIDDEN,
                format!("tool `{name}` is disabled under the `sgp` profile; use `sgp`"),
            ),
        )
    })
}

fn prepare_measured_call<E: McpEnv>(
    ctx: &CallCtx<E>,
    msg: &Value,
) -> Result<PreparedCall, Dispatch> {
    let id = msg.get("id").cloned().unwrap_or(Value::Null);
    let params = &msg["params"];
    let metric = ctx.env.telemetry().map(|_| MetricEvent {
        client_name: ctx.client_name.clone(),
        tool_profile: Some(ctx.tool_profile.as_str().to_owned()),
        ..MetricEvent::start(
            ctx.env.now_ms(),
            &ctx.repo_id,
            &ctx.session_id,
            &ctx.claims.agent_id,
            params,
            ctx.single_request_bytes
                .unwrap_or_else(|| telemetry::json_bytes(msg)),
        )
    });
    let prepared = match refuse_outside_profile(ctx, &id, params) {
        Some(refusal) => Err(refusal),
        None => prepare_tool_call(ctx, id, params, ctx.idempotency_key.as_deref()),
    };
    match prepared {
        Ok(mut call) => {
            call.metric = metric;
            Ok(call)
        }
        Err(answer) => {
            if let (Some(metric), Dispatch::Reply(reply) | Dispatch::Refused(_, reply)) =
                (metric, &answer)
            {
                record_telemetry(ctx, Some(metric), reply, tool_response(reply).as_ref());
            }
            Err(answer)
        }
    }
}

fn record_telemetry<E: McpEnv>(
    ctx: &CallCtx<E>,
    event: Option<MetricEvent>,
    reply: &Value,
    response: Option<&Value>,
) {
    if let Some(event) = event
        && let Some(logger) = ctx.env.telemetry()
    {
        logger.record(event.finish(reply, response, ctx.env.now_ms()));
    }
}

/// Settle an executed `tools/call` (`reply` = `None` when the backend task failed): metrics,
/// tx ownership, notifications, HTTP status mapping and the idempotency record.
fn finish_tool_call<E: McpEnv>(
    ctx: &CallCtx<E>,
    call: PreparedCall,
    reply: Option<Value>,
) -> Dispatch {
    let PreparedCall {
        tool,
        args,
        claim,
        msg,
        started_ms,
        metric,
    } = call;
    let Some(reply) = reply else {
        if let Some(claim) = claim {
            claim.abandon();
        }
        let reply = rpc_error(
            msg.get("id").cloned().unwrap_or(Value::Null),
            rpc_code::INTERNAL_ERROR,
            format!("tool `{tool}` failed to execute"),
        );
        record_telemetry(ctx, metric, &reply, None);
        return Dispatch::Reply(reply);
    };
    let elapsed_ms = ctx.env.now_ms().saturating_sub(started_ms);
    let response = tool_response(&reply);
    ctx.env.record_tool(&tool, response.as_ref(), elapsed_ms);
    if tool != "sgp"
        && let Some(response) = &response
    {
        after_tool_call(ctx, &tool, &args, response);
    }
    record_telemetry(ctx, metric, &reply, response.as_ref());
    let refused = reply
        .get("error")
        .and_then(|e| e.get("code"))
        .and_then(Value::as_i64)
        .and_then(|code| status_for_backend_code(code).map(|status| (code, status)));
    if let Some((code, status)) = refused {
        if code == rpc_code::LEASE_EXPIRED
            && let Some(tx_id) = args.get("tx_id").and_then(Value::as_u64)
        {
            // The tx is gone for good: stop treating it as owned by this session.
            ctx.table.release_tx(&ctx.repo_id, tx_id);
        }
        if let Some(claim) = claim {
            if code == rpc_code::LEASE_EXPIRED {
                // Final: a retry of the same request gets the same answer.
                claim.finish(&reply);
            } else {
                // Transient (busy / overloaded): the retry must really execute.
                claim.abandon();
            }
        }
        return Dispatch::Refused(status, reply);
    }
    if let Some(claim) = claim {
        claim.finish(&reply);
    }
    Dispatch::Reply(reply)
}

/// [`finish_tool_call`] on a blocking thread (#284): settling writes the durable `SQLite`
/// idempotency log (with a bounded `SQLITE_BUSY` retry), which must never stall a Tokio
/// worker. If it panics, the claim is still released (its [`ClaimGuard`] drops unsettled).
async fn finish_tool_call_blocking<E: McpEnv>(
    ctx: &CallCtx<E>,
    call: PreparedCall,
    reply: Option<Value>,
) -> Dispatch {
    let id = call.msg.get("id").cloned().unwrap_or(Value::Null);
    let ctx = ctx.clone();
    tokio::task::spawn_blocking(move || finish_tool_call(&ctx, call, reply))
        .await
        .unwrap_or_else(|_| {
            Dispatch::Reply(rpc_error(
                id,
                rpc_code::INTERNAL_ERROR,
                "could not finish tool call",
            ))
        })
}

/// Apply the same role, identity, session ownership and completion rules as a direct call.
fn run_sgp_step<E: McpEnv>(ctx: &CallCtx<E>, tool: &str, args: &Value) -> sace_mcp::ToolResponse {
    let params = json!({ "name": tool, "arguments": args });
    // The outer call holds the idempotency claim for the entire pipeline.
    let answer = match prepare_tool_call(ctx, Value::Null, &params, None) {
        Ok(call) => {
            let reply = execute_backend_tool(ctx, &call.msg);
            finish_tool_call(ctx, call, reply)
        }
        Err(answer) => answer,
    };
    let reply = match answer {
        Dispatch::Reply(reply) | Dispatch::Refused(_, reply) => reply,
        Dispatch::NoReply => Value::Null,
    };
    if let Some(response) = tool_response(&reply).and_then(|body| serde_json::from_value(body).ok())
    {
        return response;
    }
    let error = &reply["error"];
    let code = match error["code"].as_i64() {
        Some(rpc_code::FORBIDDEN) => "forbidden",
        Some(rpc_code::LEASE_EXPIRED) => "lease_expired",
        _ => "rpc_error",
    };
    sace_mcp::ToolResponse {
        ok: false,
        warnings: sace_engine::WarningDelivery::default(),
        result: json!({
            "code": code,
            "error": {
                "code": error["code"],
                "message": error["message"].as_str().unwrap_or("tool returned no response"),
            },
        }),
    }
}

/// Run a prepared call on a blocking worker for both buffered and streamed replies.
fn execute_tool_call<E: McpEnv>(ctx: &CallCtx<E>, msg: &Value) -> Option<Value> {
    if msg["params"]["name"] != "sgp" {
        return execute_backend_tool(ctx, msg);
    }
    let args = &msg["params"]["arguments"];
    let requested_ref = args.pointer("/tx/ref").and_then(Value::as_str);
    let tx_id = args.pointer("/tx/tx_id").and_then(Value::as_u64);
    // A tx-only pipeline can commit or abort and release its ownership during execution.
    let tx_ref = tx_id
        .and_then(|id| ctx.table.tx_owner(&ctx.repo_id, id))
        .and_then(|owner| owner.ref_name);
    // Preparation already checked ownership of any transaction supplied by the caller.
    let siblings = tx_id.map_or_else(Vec::new, |id| ctx.env.active_tx_siblings(&ctx.repo_id, id));
    let session_state = ctx
        .table
        .lock()
        .sessions
        .get(&ctx.session_id)
        .filter(|s| s.repo_id == ctx.repo_id && s.agent_id == ctx.claims.agent_id)
        .map(|s| Arc::clone(&s.sgp_state))
        .unwrap_or_default();
    let (mut response, ref_name) = {
        // Serialize only this session's pipelines. The session table stays available while a
        // pipeline runs, and removing the entry detaches its state from future requests.
        let mut sgp_state = session_state.lock().unwrap_or_else(PoisonError::into_inner);
        let response = sace_mcp::sgp::run_hosted(args, &mut sgp_state, |tool, args| {
            run_sgp_step(ctx, tool, &args)
        });
        let ref_name = tx_ref
            .as_deref()
            .or(requested_ref)
            .or_else(|| sgp_state.active_ref())
            .unwrap_or("main")
            .to_owned();
        (response, ref_name)
    };
    if !siblings.is_empty() {
        response.result["active_siblings"] = json!(siblings);
    }
    if response.ok
        && let Some(context) = branch_context(ctx, &ref_name, true)
    {
        response.result["branch_context"] = context;
    }
    let id = msg["id"].clone();
    Some(match serde_json::to_string(&response) {
        Ok(text) => rpc_result(
            id,
            json!({
                "isError": !response.ok,
                "content": [{ "type": "text", "text": text }],
            }),
        ),
        Err(error) => rpc_error(id, rpc_code::INTERNAL_ERROR, error.to_string()),
    })
}

/// `tools/call`: RBAC, identity pinning, tx ownership, idempotent execution.
async fn call_tool<E: McpEnv>(ctx: &CallCtx<E>, msg: &Value) -> Dispatch {
    let started = request_log::now();
    let labels = rpc_labels(msg);
    let call = match prepare_measured_call(ctx, msg) {
        Ok(call) => call,
        Err(answer) => {
            log_rpc(&ctx.repo_id, labels, &answer, started, false);
            return answer;
        }
    };
    let ctx = ctx.clone();
    // Like SSE, settle the idempotency claim even if the HTTP exchange is dropped while
    // its blocking backend continues to run.
    tokio::spawn(async move {
        let worker_ctx = ctx.clone();
        let backend_msg = call.msg.clone();
        let reply =
            tokio::task::spawn_blocking(move || execute_tool_call(&worker_ctx, &backend_msg))
                .await
                .ok()
                .flatten();
        let answer = finish_tool_call_blocking(&ctx, call, reply).await;
        log_rpc(&ctx.repo_id, labels, &answer, started, false);
        answer
    })
    .await
    .unwrap_or_else(|_| {
        Dispatch::Reply(rpc_error(
            msg["id"].clone(),
            rpc_code::INTERNAL_ERROR,
            "could not finish tool call",
        ))
    })
}

/// Dispatch one inbound JSON-RPC message.
async fn dispatch<E: McpEnv>(ctx: &CallCtx<E>, msg: &Value) -> Dispatch {
    let started = request_log::now();
    let labels = rpc_labels(msg);
    let answer = dispatch_message(ctx, msg).await;
    if labels.0 != "tools/call" {
        log_rpc(&ctx.repo_id, labels, &answer, started, false);
    }
    answer
}

async fn dispatch_message<E: McpEnv>(ctx: &CallCtx<E>, msg: &Value) -> Dispatch {
    let Some(obj) = msg.as_object() else {
        return Dispatch::Reply(rpc_error(
            Value::Null,
            rpc_code::INVALID_REQUEST,
            "JSON-RPC message must be an object",
        ));
    };
    let id = obj.get("id").cloned();
    let Some(method) = obj.get("method").and_then(Value::as_str) else {
        // A response to a server-initiated request (none are issued) needs no reply.
        if obj.contains_key("result") || obj.contains_key("error") {
            return Dispatch::NoReply;
        }
        return Dispatch::Reply(rpc_error(
            id.unwrap_or(Value::Null),
            rpc_code::INVALID_REQUEST,
            "missing `method`",
        ));
    };
    // Notifications (`notifications/initialized`, `notifications/cancelled`, ...) are accepted.
    let Some(id) = id else {
        return Dispatch::NoReply;
    };
    match method {
        "initialize" => {
            let metric = ctx.env.telemetry().map(|_| MetricEvent {
                client_name: ctx.client_name.clone(),
                tool_profile: Some(ctx.tool_profile.as_str().to_owned()),
                ..MetricEvent::start(
                    ctx.env.now_ms(),
                    &ctx.repo_id,
                    &ctx.session_id,
                    &ctx.claims.agent_id,
                    &json!({ "name": "initialize" }),
                    ctx.single_request_bytes
                        .unwrap_or_else(|| telemetry::json_bytes(msg)),
                )
            });
            let reply = initialize(ctx, id, &msg["params"]).await;
            if let Some(mut event) = metric
                && let Some(logger) = ctx.env.telemetry()
            {
                event.ok = true;
                event.duration_ms = ctx.env.now_ms().saturating_sub(event.ts_ms);
                event.response_bytes = telemetry::json_bytes(&reply);
                logger.record(event);
            }
            Dispatch::Reply(reply)
        }
        "ping" => Dispatch::Reply(rpc_result(id, json!({}))),
        "tools/list" => Dispatch::Reply(rpc_result(
            id,
            json!({ "tools": tools_for(ctx.claims.role, ctx.tool_profile) }),
        )),
        "tools/call" => call_tool(ctx, msg).await,
        other => Dispatch::Reply(rpc_error(
            id,
            rpc_code::METHOD_NOT_FOUND,
            format!("method not found: {other}"),
        )),
    }
}

/// SSE event framing one JSON-RPC message.
fn sse_event(msg: &Value) -> Event {
    Event::default().event("message").data(msg.to_string())
}

/// `POST /v1/repos/{repo}/mcp`.
async fn post_mcp<E: McpEnv>(
    State(env): State<E>,
    Extension(table): Extension<Arc<SessionTable>>,
    Path(repo_id): Path<String>,
    headers: HeaderMap,
    uri: Uri,
    body: Bytes,
) -> Response {
    let (claims, backend) = match authorize(&env, &headers, &repo_id).await {
        Ok(ok) => ok,
        Err(resp) => return *resp,
    };
    // A typo fails loudly (400) instead of silently advertising a different tool set.
    let tool_profile = match query_tool_profile(uri.query(), env.tool_profile()) {
        Ok(profile) => profile,
        Err(e) => {
            return http_error(
                StatusCode::BAD_REQUEST,
                rpc_code::INVALID_PARAMS,
                format!("`?profile=`: {e}"),
            );
        }
    };
    let Some(format) = reply_format(&headers) else {
        return http_error(
            StatusCode::NOT_ACCEPTABLE,
            rpc_code::INVALID_REQUEST,
            "`Accept` must include application/json or text/event-stream",
        );
    };
    let parsed: Value = match serde_json::from_slice(&body) {
        Ok(v) => v,
        Err(e) => {
            return http_error(
                StatusCode::BAD_REQUEST,
                rpc_code::PARSE_ERROR,
                format!("parse error: {e}"),
            );
        }
    };
    let (messages, batched) = match parsed {
        Value::Array(items) if items.is_empty() => {
            return http_error(
                StatusCode::BAD_REQUEST,
                rpc_code::INVALID_REQUEST,
                "empty JSON-RPC batch",
            );
        }
        Value::Array(items) => (items, true),
        single => (vec![single], false),
    };
    let idempotency_key = match idempotency_key(&headers) {
        Ok(key) => key,
        Err(resp) => return *resp,
    };
    if batched && idempotency_key.is_some() {
        return http_error(
            StatusCode::BAD_REQUEST,
            rpc_code::INVALID_REQUEST,
            "`Idempotency-Key` applies to a single `tools/call`, not a batch",
        );
    }
    let is_initialize = messages
        .iter()
        .any(|m| m.get("method").and_then(Value::as_str) == Some("initialize"));
    let session_id = if is_initialize {
        if batched {
            return http_error(
                StatusCode::BAD_REQUEST,
                rpc_code::INVALID_REQUEST,
                "`initialize` must not be part of a JSON-RPC batch",
            );
        }
        // Display only: commit authorship always stays the Bearer identity.
        let client_name = messages
            .first()
            .and_then(|m| m.pointer("/params/clientInfo/name"))
            .and_then(Value::as_str)
            .and_then(crate::session_token::sanitize_client_name);
        table.create_session(&claims.agent_id, &repo_id, env.now_ms(), client_name)
    } else {
        match require_session(&table, &headers, &claims, &repo_id) {
            Ok(sid) => sid,
            Err(resp) => return *resp,
        }
    };
    let session_tag = crate::session_token::session_tag(&session_id);
    let client_name = table.session_client_name(&session_id);
    let ctx = CallCtx {
        env,
        claims,
        repo_id,
        session_id,
        session_tag,
        client_name,
        backend,
        table,
        idempotency_key,
        single_request_bytes: (!batched).then_some(body.len()),
        tool_profile,
    };
    ctx.env.record_mcp_session(&session_seen(&ctx, None));
    if !batched
        && let Some(single) = messages.first()
        && let Some(mode) = stream_mode(&headers, format, single)
    {
        let session_id = ctx.session_id.clone();
        let resp = stream_tool_call(ctx, single, mode, format);
        return with_session_header(resp, &session_id);
    }
    let mut outcomes = Vec::with_capacity(messages.len());
    for msg in &messages {
        outcomes.push(dispatch(&ctx, msg).await);
    }
    dispatch_response(format, batched, outcomes, &ctx.session_id)
}

/// Frame the dispatch outcomes of one `POST` (in message order) as its HTTP response: `202`
/// when nothing needs a reply; a single refused message lends its status (and `Retry-After`).
fn dispatch_response(
    format: ReplyFormat,
    batched: bool,
    outcomes: Vec<Dispatch>,
    session_id: &str,
) -> Response {
    let mut status = StatusCode::OK;
    let mut retry_after: Option<u64> = None;
    let mut replies = Vec::new();
    for outcome in outcomes {
        match outcome {
            Dispatch::NoReply => {}
            Dispatch::Reply(reply) => replies.push(reply),
            Dispatch::Refused(refused, reply) => {
                if !batched {
                    status = refused;
                    retry_after = reply
                        .pointer("/error/data/retry_after_secs")
                        .and_then(Value::as_u64);
                }
                replies.push(reply);
            }
        }
    }
    let resp = if replies.is_empty() {
        StatusCode::ACCEPTED.into_response()
    } else {
        match format {
            ReplyFormat::Json => {
                let payload = if batched {
                    Value::Array(replies)
                } else {
                    replies.into_iter().next().unwrap_or(Value::Null)
                };
                (status, Json(payload)).into_response()
            }
            ReplyFormat::EventStream => {
                let events: Vec<Result<Event, Infallible>> =
                    replies.iter().map(|r| Ok(sse_event(r))).collect();
                (status, Sse::new(tokio_stream::iter(events))).into_response()
            }
        }
    };
    let mut resp = with_session_header(resp, session_id);
    if status == StatusCode::TOO_MANY_REQUESTS
        && let Some(secs) = retry_after
        && let Ok(value) = HeaderValue::from_str(&secs.to_string())
    {
        resp.headers_mut().insert(RETRY_AFTER, value);
    }
    resp
}

/// What a streamed `tools/call` reply emits while the call is still executing.
#[derive(Debug, Clone, PartialEq)]
enum StreamMode {
    /// MCP `notifications/progress` echoing the request's `params._meta.progressToken`.
    Progress(Value),
    /// SSE `: keepalive` comments (an SSE-only client that sent no progress token).
    KeepAlive,
}

/// Whether a single-message `POST` gets a streamed SSE reply: a `tools/call` request whose
/// client accepts `text/event-stream` and either sent a `params._meta.progressToken` (string or
/// number) or accepts ONLY `text/event-stream`. Everything else keeps the buffered reply.
fn stream_mode(headers: &HeaderMap, format: ReplyFormat, msg: &Value) -> Option<StreamMode> {
    if msg.get("method").and_then(Value::as_str) != Some("tools/call") || msg.get("id").is_none() {
        return None;
    }
    if !accept_list(headers).contains("text/event-stream") {
        return None;
    }
    match msg.pointer("/params/_meta/progressToken") {
        Some(token @ (Value::String(_) | Value::Number(_))) => {
            Some(StreamMode::Progress(token.clone()))
        }
        _ if format == ReplyFormat::EventStream => Some(StreamMode::KeepAlive),
        _ => None,
    }
}

/// MCP `notifications/progress` for a call that is still executing.
fn progress_notification(token: &Value, progress: u64, tool: &str, elapsed: Duration) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "notifications/progress",
        "params": {
            "progressToken": token,
            "progress": progress,
            "message": format!("{tool} running ({}s)", elapsed.as_secs()),
        },
    })
}

/// Answer one `tools/call` as an SSE stream: pre-execution refusals and idempotent replays are
/// answered as usual (with their HTTP status); otherwise the response is `200 text/event-stream`
/// carrying a progress event (or keepalive comment) every [`McpEnv::progress_interval`] while the
/// backend executes, then the final JSON-RPC reply, after which the stream closes.
///
/// Execution and its bookkeeping (idempotency record, tx ownership, notifications, metrics) run
/// on a detached task that owns the call: a client that disconnects mid-call never leaves its
/// `Idempotency-Key` in flight, and a stalled reader only drops ticks.
fn stream_tool_call<E: McpEnv>(
    ctx: CallCtx<E>,
    msg: &Value,
    mode: StreamMode,
    format: ReplyFormat,
) -> Response {
    let requested_at = request_log::now();
    let labels = rpc_labels(msg);
    let call = match prepare_measured_call(&ctx, msg) {
        Ok(call) => call,
        Err(answer) => {
            log_rpc(&ctx.repo_id, labels, &answer, requested_at, false);
            return dispatch_response(format, false, vec![answer], &ctx.session_id);
        }
    };
    let interval = ctx.env.progress_interval().max(Duration::from_millis(1));
    let (events, rx) = mpsc::channel::<Event>(STREAM_BUFFER);
    tokio::spawn(async move {
        let worker_ctx = ctx.clone();
        let backend_msg = call.msg.clone();
        let mut execution =
            tokio::task::spawn_blocking(move || execute_tool_call(&worker_ctx, &backend_msg));
        let started = tokio::time::Instant::now();
        let mut ticker = tokio::time::interval_at(started + interval, interval);
        ticker.set_missed_tick_behavior(tokio::time::MissedTickBehavior::Delay);
        let mut ticks: u64 = 0;
        let reply = loop {
            tokio::select! {
                biased;
                joined = &mut execution => break joined.ok().flatten(),
                _ = ticker.tick() => {
                    ticks += 1;
                    let event = match &mode {
                        StreamMode::Progress(token) => sse_event(&progress_notification(
                            token,
                            ticks,
                            &call.tool,
                            started.elapsed(),
                        )),
                        StreamMode::KeepAlive => Event::default().comment("keepalive"),
                    };
                    // Full (stalled reader) or closed (client gone): drop the tick, keep going.
                    let _ = events.try_send(event);
                }
            }
        };
        let answer = finish_tool_call_blocking(&ctx, call, reply).await;
        log_rpc(&ctx.repo_id, labels, &answer, requested_at, true);
        let answer = match answer {
            Dispatch::Reply(reply) | Dispatch::Refused(_, reply) => reply,
            Dispatch::NoReply => return,
        };
        let _ = events.send(sse_event(&answer)).await;
    });
    let stream = ReceiverStream::new(rx).map(Ok::<Event, Infallible>);
    (StatusCode::OK, Sse::new(stream)).into_response()
}

/// `GET /v1/repos/{repo}/mcp`: the session's server-initiated notification stream.
async fn get_mcp<E: McpEnv>(
    State(env): State<E>,
    Extension(table): Extension<Arc<SessionTable>>,
    Path(repo_id): Path<String>,
    headers: HeaderMap,
) -> Response {
    let (claims, _backend) = match authorize(&env, &headers, &repo_id).await {
        Ok(ok) => ok,
        Err(resp) => return *resp,
    };
    if !accept_list(&headers).contains("text/event-stream") {
        return http_error(
            StatusCode::NOT_ACCEPTABLE,
            rpc_code::INVALID_REQUEST,
            "`GET` requires `Accept: text/event-stream`",
        );
    }
    let session_id = match require_session(&table, &headers, &claims, &repo_id) {
        Ok(sid) => sid,
        Err(resp) => return *resp,
    };
    let Some(rx) = table.subscribe(&session_id) else {
        return http_error(
            StatusCode::NOT_FOUND,
            rpc_code::SESSION_NOT_FOUND,
            "unknown or terminated MCP session; re-`initialize`",
        );
    };
    // Lagged notifications are dropped; the stream ends when the session is terminated (the
    // `None` sentinel after the session channel closes stops the merged stream too).
    let session = BroadcastStream::new(rx)
        .filter_map(Result::ok)
        .map(Some)
        .chain(tokio_stream::once(None));
    let merged: BoxStream<'static, Option<Value>> = match env.repo_events(&repo_id) {
        Some(repo_events) => Box::pin(session.merge(repo_events.map(Some))),
        None => Box::pin(session),
    };
    let stream = merged
        .take_while(Option::is_some)
        .filter_map(|msg| msg)
        .map(|msg| Ok::<Event, Infallible>(sse_event(&msg)));
    let resp = Sse::new(stream)
        .keep_alive(KeepAlive::default())
        .into_response();
    with_session_header(resp, &session_id)
}

/// `DELETE /v1/repos/{repo}/mcp`: terminate the session and abort the txs it left open.
async fn delete_mcp<E: McpEnv>(
    State(env): State<E>,
    Extension(table): Extension<Arc<SessionTable>>,
    Path(repo_id): Path<String>,
    headers: HeaderMap,
) -> Response {
    let (claims, backend) = match authorize(&env, &headers, &repo_id).await {
        Ok(ok) => ok,
        Err(resp) => return *resp,
    };
    let session_id = match require_session(&table, &headers, &claims, &repo_id) {
        Ok(sid) => sid,
        Err(resp) => return *resp,
    };
    // Every tx this session holds: the RAM cache AND the durable bindings (after a restart the
    // cache is empty, but the session's txs are still open).
    let mut held: BTreeSet<u64> = table
        .terminate(&session_id)
        .into_iter()
        .map(|(_, tx_id)| tx_id)
        .collect();
    let durable = backend.clone();
    let sid = session_id.clone();
    if let Ok(txs) = tokio::task::spawn_blocking(move || durable.session_txs(&sid)).await {
        held.extend(txs);
    }
    for tx_id in held {
        let abort = json!({
            "jsonrpc": "2.0",
            "id": 0,
            "method": "tools/call",
            "params": { "name": "abort", "arguments": { "tx_id": tx_id } },
        });
        let _ = run_backend(backend.clone(), session_id.clone(), abort, claims.clone()).await;
    }
    StatusCode::NO_CONTENT.into_response()
}

/// MCP Streamable HTTP routes for any [`McpEnv`] (tests mount it on a fake env), signing
/// sessions with an ephemeral key.
pub fn router<E: McpEnv>() -> Router<E> {
    router_with_table(Arc::new(SessionTable::new()))
}

/// [`router`] over an explicit session table (e.g. one whose signer uses the persisted
/// `session.key`, or one shared across a simulated restart).
pub fn router_with_table<E: McpEnv>(table: Arc<SessionTable>) -> Router<E> {
    Router::new()
        .route(
            "/v1/repos/{repo}/mcp",
            post(post_mcp::<E>)
                .get(get_mcp::<E>)
                .delete(delete_mcp::<E>),
        )
        .layer(Extension(table))
}

/// Production environment: Bearer tokens from [`crate::auth`], repos from [`crate::registry`].
impl McpEnv for AppState {
    fn authenticate(&self, bearer_token: &str) -> Option<AgentClaims> {
        self.auth.verify_bearer(bearer_token).ok()
    }

    fn repo_backend(&self, repo_id: &str) -> Option<Arc<dyn McpBackend>> {
        // Unknown / unregistered repos (and registry failures) fail closed as 404.
        let handle: Arc<dyn McpBackend> = self.registry.open_or_get(repo_id).ok()?;
        Some(handle)
    }

    fn active_tx_siblings(&self, repo_id: &str, tx_id: u64) -> Vec<Value> {
        self.registry
            .open_or_get(repo_id)
            .map(|handle| handle.active_tx_siblings(tx_id))
            .unwrap_or_default()
    }

    fn publish_commit(
        &self,
        repo_id: &str,
        commit_id: &str,
        agent_id: &str,
        changed_symbols: Vec<String>,
    ) -> bool {
        // The ONE increment site of `sace_commits_total` (every landed MCP commit / merge).
        crate::metrics::ServerMetrics::inc(&self.metrics.commits_total);
        // The hub carries landed commits. Live presence is read from the repo runtime.
        // `self.events` IS the registry's hub, so this single publish reaches
        // `/v1/repos/{repo}/events`, every MCP `GET` stream and `RepoHandle::events()`.
        let host = self.status.client_machine(agent_id, repo_id);
        self.events.publish(
            repo_id,
            RepoEvent::commit(commit_id, agent_id, changed_symbols).with_host(host),
        );
        true
    }

    fn repo_events(&self, repo_id: &str) -> Option<BoxStream<'static, Value>> {
        let stream = self
            .events
            .bus(repo_id)
            .subscribe_messages(None)
            .map(|message| bus_notification(&message));
        Some(Box::pin(stream))
    }

    fn now_ms(&self) -> u64 {
        self.clock.now_ms()
    }

    fn tool_profile(&self) -> ToolProfile {
        self.config.tool_profile
    }

    fn telemetry(&self) -> Option<&TelemetryLogger> {
        self.telemetry.as_deref()
    }

    fn record_mcp_session(&self, seen: &McpSessionSeen<'_>) {
        self.status.record_session_client(seen);
    }

    fn record_tool(&self, tool: &str, response: Option<&Value>, elapsed_ms: u64) {
        use crate::metrics::ServerMetrics;
        let Some(response) = response else {
            return;
        };
        let ok = response.get("ok").and_then(Value::as_bool).unwrap_or(false);
        let metrics = &self.metrics;
        if tool == "commit" {
            metrics.commit_duration_ms.observe_ms(elapsed_ms);
            if !ok {
                ServerMetrics::inc(&metrics.commits_failed_total);
                let result = response.get("result");
                let conflict = result
                    .and_then(|r| r.get("conflict"))
                    .and_then(Value::as_bool)
                    .unwrap_or_else(|| {
                        result
                            .and_then(|r| r.get("error"))
                            .and_then(Value::as_str)
                            .is_some_and(|e| e.to_ascii_lowercase().contains("conflict"))
                    });
                if conflict {
                    ServerMetrics::inc(&metrics.conflicts_total);
                }
            }
        } else if required_role(tool) == Role::Read {
            ServerMetrics::inc(&metrics.reads_total);
            metrics.read_duration_ms.observe_ms(elapsed_ms);
        } else if ok && ToolDescriptor::of(tool).is_tx_stage_tool {
            ServerMetrics::inc(&metrics.writes_total);
        }
    }
}

/// One repo event-bus message as an MCP `notifications/message`.
fn bus_notification(message: &BusMessage) -> Value {
    match message {
        BusMessage::Event(event) => sace_notification(
            "info",
            json!({
                "kind": event.kind.as_str(),
                "repo_id": event.repo_id,
                "agent_id": event.agent_id,
                "commit_id": event.commit_id,
                "seq": event.seq,
                "changed_symbols": event.changed_symbols,
            }),
        ),
        BusMessage::Overflow(notice) => {
            let mut data = serde_json::to_value(notice).unwrap_or_else(|_| json!({}));
            if let Some(obj) = data.as_object_mut() {
                obj.insert("kind".to_string(), Value::from("overflow"));
            }
            sace_notification("warning", data)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{IDEMPOTENCY_HEADER, McpBackend, McpEnv, PROTOCOL_VERSION, SESSION_HEADER, router};
    use crate::auth::{AgentClaims, Role};
    use axum::Router;
    use axum::body::Body;
    use axum::http::{Method, Request, StatusCode, header};
    use http_body_util::BodyExt;
    use sace_engine::{CompatClass, LanguageAdapter, MemoryStore, SoundnessMode};
    use sace_mcp::{McpServer, ToolProfile};
    use sace_model::{
        Container, ContainerId, Contract, Diagnostic, ProjectedContainer, Snapshot, SymbolId,
        SymbolVersion,
    };
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::sync::{Arc, Mutex};
    use std::time::Duration;
    use tower::ServiceExt;

    const REPO: &str = "demo";
    const SYM: &str = "sym_greet";

    /// Accept-everything adapter: the transport, not validation, is under test.
    #[derive(Debug)]
    struct OpenAdapter;

    impl LanguageAdapter for OpenAdapter {
        fn language(&self) -> &'static str {
            "mock"
        }
        fn soundness_mode(&self) -> SoundnessMode {
            SoundnessMode::StaticSound
        }
        fn compute_derived_writes(
            &self,
            _snapshot: &Snapshot,
            _writes: &BTreeMap<SymbolId, SymbolVersion>,
        ) -> BTreeMap<SymbolId, SymbolVersion> {
            BTreeMap::new()
        }
        fn classify_compat(&self, old: &Contract, new: &Contract) -> CompatClass {
            if old.contract_hash == new.contract_hash {
                CompatClass::Identical
            } else {
                CompatClass::Compatible
            }
        }
        fn impacted(&self, _snapshot: &Snapshot, _target: &SymbolId) -> BTreeSet<SymbolId> {
            BTreeSet::new()
        }
        fn validate_scoped(
            &self,
            _snapshot: &Snapshot,
            _to_check: &BTreeSet<SymbolId>,
        ) -> Result<(), Vec<Diagnostic>> {
            Ok(())
        }
        fn project_container(
            &self,
            _snapshot: &Snapshot,
            _container_id: &ContainerId,
        ) -> Result<ProjectedContainer, String> {
            Err("projection not needed".into())
        }
    }

    /// A real `McpServer` over an in-memory store holding one symbol.
    struct MemBackend {
        state: Mutex<(McpServer, MemoryStore)>,
    }

    impl McpBackend for MemBackend {
        fn handle_jsonrpc(&self, session_key: &str, msg: &Value) -> Option<Value> {
            let mut guard = self.state.lock().unwrap();
            let (server, store) = &mut *guard;
            server.handle_jsonrpc(store, &OpenAdapter, session_key, msg)
        }
    }

    fn seeded_backend() -> Arc<dyn McpBackend> {
        seeded_mem_backend()
    }

    fn seeded_mem_backend() -> Arc<MemBackend> {
        let mut sv = SymbolVersion {
            symbol_id: SYM.into(),
            alive: true,
            language: "mock".into(),
            kind: "function".into(),
            display_name: "greet".into(),
            namespace: "value".into(),
            container_id: "ctr_demo".into(),
            parent_id: None,
            visibility: "exported".into(),
            body: "fn greet() {}".into(),
            doc: String::new(),
            contract: Contract::new("mock", "fn greet()"),
            refs: BTreeSet::new(),
            order_rank: 0,
            body_hash: String::new(),
            version_hash: String::new(),
            body_commit: String::new(),
            meta_commit: String::new(),
            last_commit: String::new(),
            sym_ver: 0,
            source_line: None,
        };
        sv.rehash();
        let mut ctr = Container::new("ctr_demo", "mock", "module", "src/demo.mock", false);
        ctr.members = vec![SYM.into()];
        ctr.rehash();
        let snap = Snapshot::from_maps(
            BTreeMap::from([(SYM.into(), sv)]),
            BTreeMap::from([("ctr_demo".into(), ctr)]),
        );
        let (store, _root) = MemoryStore::init_with_root(snap, "main");
        Arc::new(MemBackend {
            state: Mutex::new((McpServer::new(2, 10), store)),
        })
    }

    /// #284: an `Idempotency-Key` claim dropped unsettled (a panic or early return between
    /// `prepare_tool_call` and `finish_tool_call`) is released, so a retry executes instead of
    /// meeting `409 InFlight`; a finished claim replays and its drop releases nothing.
    #[test]
    fn an_unsettled_idempotency_claim_is_released_on_drop() {
        use super::{ClaimGuard, IdempotencyClaim, SessionTable};
        let backend: Arc<dyn McpBackend> = seeded_mem_backend();
        let table = Arc::new(SessionTable::new());
        let guard = |scope: &(String, String, String)| {
            assert!(matches!(
                table.claim_idempotent(scope, "fp"),
                IdempotencyClaim::Fresh
            ));
            ClaimGuard::new(
                Arc::clone(&backend),
                Arc::clone(&table),
                scope.clone(),
                "fp".into(),
            )
        };
        let scope = |key: &str| {
            (
                REPO.to_string(),
                "agent".to_string(),
                format!("s\u{1f}{key}"),
            )
        };

        let dropped = scope("dropped");
        {
            let _claim = guard(&dropped);
            assert!(matches!(
                table.claim_idempotent(&dropped, "fp"),
                IdempotencyClaim::InFlight
            ));
        }
        assert!(
            matches!(
                table.claim_idempotent(&dropped, "fp"),
                IdempotencyClaim::Fresh
            ),
            "an unsettled claim must not stay in flight"
        );

        let panicked = scope("panicked");
        let claim = guard(&panicked);
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
            let _claim = claim;
            panic!("tool call panicked before finish_tool_call");
        }));
        assert!(outcome.is_err());
        assert!(matches!(
            table.claim_idempotent(&panicked, "fp"),
            IdempotencyClaim::Fresh
        ));

        let finished = scope("finished");
        guard(&finished).finish(&json!({ "jsonrpc": "2.0", "result": 1 }));
        assert!(matches!(
            table.claim_idempotent(&finished, "fp"),
            IdempotencyClaim::Replay(_)
        ));

        let abandoned = scope("abandoned");
        guard(&abandoned).abandon();
        assert!(matches!(
            table.claim_idempotent(&abandoned, "fp"),
            IdempotencyClaim::Fresh
        ));
    }

    #[derive(Clone)]
    struct TestEnv {
        tokens: Arc<BTreeMap<String, AgentClaims>>,
        backend: Arc<dyn McpBackend>,
        progress_interval: Duration,
        /// `None`: the server default ([`ToolProfile::default`], `sgp`). Legacy raw-tool tests
        /// opt into `core`, the pre-`sgp` default.
        tool_profile: Option<ToolProfile>,
    }

    impl McpEnv for TestEnv {
        fn authenticate(&self, bearer_token: &str) -> Option<AgentClaims> {
            self.tokens.get(bearer_token).cloned()
        }
        fn repo_backend(&self, repo_id: &str) -> Option<Arc<dyn McpBackend>> {
            (repo_id == REPO).then(|| self.backend.clone())
        }
        fn progress_interval(&self) -> Duration {
            self.progress_interval
        }
        fn tool_profile(&self) -> ToolProfile {
            self.tool_profile.unwrap_or_default()
        }
    }

    fn claims(agent: &str, role: Role, repos: &[&str]) -> AgentClaims {
        AgentClaims {
            agent_id: agent.into(),
            role,
            repos: repos.iter().map(ToString::to_string).collect(),
            allow_paths: Vec::new(),
            deny_paths: Vec::new(),
            allow_protected: false,
        }
    }

    /// Tokens: `t-alice` (commit), `t-bob` (commit), `t-reader` (read), `t-outsider` (other repo).
    fn app() -> Router {
        app_with(seeded_backend())
    }

    fn app_with(backend: Arc<dyn McpBackend>) -> Router {
        app_with_interval(backend, super::DEFAULT_PROGRESS_INTERVAL)
    }

    fn app_with_interval(backend: Arc<dyn McpBackend>, progress_interval: Duration) -> Router {
        app_on(router::<TestEnv>(), backend, progress_interval)
    }

    /// The test tokens on `routes` (e.g. a router over an explicit, shared-key session table).
    fn app_on(
        routes: Router<TestEnv>,
        backend: Arc<dyn McpBackend>,
        progress_interval: Duration,
    ) -> Router {
        app_on_profile(routes, backend, progress_interval, Some(ToolProfile::Core))
    }

    /// [`app`] serving the server's default tool profile (`sgp`, enforced at `tools/call`).
    fn default_profile_app() -> Router {
        app_on_profile(
            router::<TestEnv>(),
            seeded_backend(),
            super::DEFAULT_PROGRESS_INTERVAL,
            None,
        )
    }

    fn app_on_profile(
        routes: Router<TestEnv>,
        backend: Arc<dyn McpBackend>,
        progress_interval: Duration,
        tool_profile: Option<ToolProfile>,
    ) -> Router {
        let tokens = BTreeMap::from([
            (
                "t-alice".to_string(),
                claims("alice", Role::Commit, &[REPO]),
            ),
            (
                "t-alice-read".to_string(),
                claims("alice", Role::Read, &[REPO]),
            ),
            (
                // Same agent and role as `t-alice`, narrower path scope (#215).
                "t-alice-narrow".to_string(),
                AgentClaims {
                    deny_paths: vec!["src/**".into()],
                    ..claims("alice", Role::Commit, &[REPO])
                },
            ),
            (
                // Same agent and role as `t-alice`, wider protected grant (#215).
                "t-alice-protected".to_string(),
                AgentClaims {
                    allow_protected: true,
                    ..claims("alice", Role::Commit, &[REPO])
                },
            ),
            ("t-bob".to_string(), claims("bob", Role::Commit, &["*"])),
            (
                "t-reader".to_string(),
                claims("reader", Role::Read, &[REPO]),
            ),
            (
                "t-outsider".to_string(),
                claims("outsider", Role::Admin, &["other"]),
            ),
        ]);
        routes.with_state(TestEnv {
            tokens: Arc::new(tokens),
            backend,
            progress_interval,
            tool_profile,
        })
    }

    struct Reply {
        status: StatusCode,
        session: Option<String>,
        content_type: String,
        text: String,
    }

    impl Reply {
        fn json(&self) -> Value {
            serde_json::from_str(&self.text).unwrap()
        }
        /// The `ToolResponse` inside a `tools/call` result.
        fn tool(&self) -> Value {
            let v = self.json();
            serde_json::from_str(v["result"]["content"][0]["text"].as_str().unwrap()).unwrap()
        }
    }

    fn request(
        method: Method,
        token: Option<&str>,
        session: Option<&str>,
        extra: &[(&str, &str)],
        body: Option<&Value>,
    ) -> Request<Body> {
        let mut req = Request::builder()
            .method(method)
            .uri(format!("/v1/repos/{REPO}/mcp"))
            .header(header::CONTENT_TYPE, "application/json");
        if let Some(token) = token {
            req = req.header(header::AUTHORIZATION, format!("Bearer {token}"));
        }
        if let Some(session) = session {
            req = req.header(SESSION_HEADER, session);
        }
        for (k, v) in extra {
            req = req.header(*k, *v);
        }
        req.body(body.map_or_else(Body::empty, |b| Body::from(b.to_string())))
            .unwrap()
    }

    async fn send(app: &Router, req: Request<Body>) -> Reply {
        let resp = app.clone().oneshot(req).await.unwrap();
        let status = resp.status();
        let session = resp
            .headers()
            .get(SESSION_HEADER)
            .map(|v| v.to_str().unwrap().to_string());
        let content_type = resp
            .headers()
            .get(header::CONTENT_TYPE)
            .map(|v| v.to_str().unwrap().to_string())
            .unwrap_or_default();
        let bytes = resp.into_body().collect().await.unwrap().to_bytes();
        Reply {
            status,
            session,
            content_type,
            text: String::from_utf8(bytes.to_vec()).unwrap(),
        }
    }

    async fn rpc(app: &Router, token: &str, session: &str, method: &str, params: Value) -> Reply {
        let body = json!({ "jsonrpc": "2.0", "id": 7, "method": method, "params": params });
        send(
            app,
            request(Method::POST, Some(token), Some(session), &[], Some(&body)),
        )
        .await
    }

    async fn call(app: &Router, token: &str, session: &str, tool: &str, args: Value) -> Reply {
        rpc(
            app,
            token,
            session,
            "tools/call",
            json!({ "name": tool, "arguments": args }),
        )
        .await
    }

    async fn initialize(app: &Router, token: &str) -> String {
        let body = json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": PROTOCOL_VERSION, "capabilities": {},
                        "clientInfo": { "name": "spoofed-name", "version": "1" } },
        });
        let reply = send(
            app,
            request(Method::POST, Some(token), None, &[], Some(&body)),
        )
        .await;
        assert_eq!(reply.status, StatusCode::OK, "{}", reply.text);
        assert_eq!(reply.json()["result"]["protocolVersion"], PROTOCOL_VERSION);
        let session = reply.session.expect("initialize assigns Mcp-Session-Id");
        let initialized = json!({ "jsonrpc": "2.0", "method": "notifications/initialized" });
        let ack = send(
            app,
            request(
                Method::POST,
                Some(token),
                Some(&session),
                &[],
                Some(&initialized),
            ),
        )
        .await;
        assert_eq!(ack.status, StatusCode::ACCEPTED);
        session
    }

    fn tool_names(reply: &Reply) -> BTreeSet<String> {
        reply.json()["result"]["tools"]
            .as_array()
            .unwrap()
            .iter()
            .map(|t| t["name"].as_str().unwrap().to_string())
            .collect()
    }

    /// The server default (`sgp`): `tools/list` shows only `sgp`, every other external
    /// `tools/call` is refused with `403` / `-32003`, and `sgp` pipelines (including `move`,
    /// `preview`, `impacted` and the admin-only `export_git`) run with per-step role checks.
    #[tokio::test]
    async fn default_profile_lists_and_accepts_only_sgp() {
        let app = default_profile_app();
        let alice = initialize(&app, "t-alice").await;
        let reader = initialize(&app, "t-reader").await;
        let list = rpc(&app, "t-alice", &alice, "tools/list", json!({})).await;
        assert_eq!(
            tool_names(&list),
            BTreeSet::from(["sgp".to_string()]),
            "{}",
            list.text
        );
        for (tool, args) in [
            ("head", json!({})),
            ("read_container", json!({ "path": "src/demo.mock" })),
            (
                "write_file",
                json!({ "tx_id": 1, "path": "src/x.mock", "content": "x" }),
            ),
        ] {
            for (token, session) in [("t-alice", &alice), ("t-reader", &reader)] {
                let refused = call(&app, token, session, tool, args.clone()).await;
                assert_eq!(refused.status, StatusCode::FORBIDDEN, "{}", refused.text);
                let error = &refused.json()["error"];
                assert_eq!(
                    error["code"],
                    super::rpc_code::FORBIDDEN,
                    "{}",
                    refused.text
                );
                assert_eq!(
                    error["message"],
                    format!("tool `{tool}` is disabled under the `sgp` profile; use `sgp`")
                );
            }
        }
        let read = call(
            &app,
            "t-reader",
            &reader,
            "sgp",
            json!({ "steps": [{ "op": "head" }, { "op": "read", "target": SYM }] }),
        )
        .await;
        assert_eq!(read.status, StatusCode::OK, "{}", read.text);
        assert_eq!(read.tool()["ok"], true, "{}", read.text);

        // `impacted` on the committed ref, handles on its tests; `preview` keeps the tx.
        let impacted = call(
            &app,
            "t-reader",
            &reader,
            "sgp",
            json!({ "steps": [{ "op": "impacted", "target": SYM }] }),
        )
        .await
        .tool();
        assert_eq!(impacted["ok"], true, "{impacted}");
        let plan = &impacted["result"]["steps"][0]["result"];
        assert!(
            plan["tests"].is_array() && plan["symbol_ids"].is_array(),
            "{plan}"
        );
        let previewed = call(
            &app,
            "t-alice",
            &alice,
            "sgp",
            json!({ "steps": [
                { "op": "edit", "target": SYM, "body": "fn greet() { previewed() }" },
                { "op": "preview" },
                { "op": "impacted" },
                { "op": "move", "moves": [{ "from_path": "src/demo.mock", "to_path": "src/moved.mock" }], "dry_run": true },
            ] }),
        )
        .await
        .tool();
        let steps = &previewed["result"]["steps"];
        assert!(
            steps[1]["result"]["would_commit"].is_boolean(),
            "{previewed}"
        );
        assert!(steps[2]["result"]["tests"].is_array(), "{previewed}");
        // The mock adapter cannot plan moves: the canonical tool ran and reported that.
        assert_eq!(previewed["ok"], false, "{previewed}");
        assert_eq!(previewed["result"]["error"]["op"], "move", "{previewed}");
        assert!(
            previewed["result"]["error"]["reason"]
                .as_str()
                .unwrap()
                .contains("plan_move_containers"),
            "{previewed}"
        );

        // `export_git` writes host paths: Admin only, even inside a pipeline.
        for (token, session) in [("t-alice", &alice), ("t-reader", &reader)] {
            let denied = call(
                &app,
                token,
                session,
                "sgp",
                json!({ "steps": [{ "op": "export_git", "out_dir": "/tmp/sace-sgp-export-denied" }] }),
            )
            .await
            .tool();
            assert_eq!(denied["ok"], false, "{denied}");
            assert_eq!(denied["result"]["error"]["op"], "export_git", "{denied}");
            assert_eq!(denied["result"]["error"]["code"], "forbidden", "{denied}");
        }
        assert!(!std::path::Path::new("/tmp/sace-sgp-export-denied").exists());

        // The explicit escape hatch: `?profile=full` lists and calls canonical tools again.
        let head = json!({ "jsonrpc": "2.0", "id": 8, "method": "tools/call",
                           "params": { "name": "head", "arguments": {} } });
        let mut req = request(
            Method::POST,
            Some("t-alice"),
            Some(&alice),
            &[],
            Some(&head),
        );
        *req.uri_mut() = format!("/v1/repos/{REPO}/mcp?profile=full")
            .parse()
            .unwrap();
        let reply = send(&app, req).await;
        assert_eq!(reply.status, StatusCode::OK, "{}", reply.text);
        assert_eq!(reply.tool()["ok"], true, "{}", reply.text);
    }

    #[tokio::test]
    async fn profile_query_narrows_tools_list_but_never_tools_call() {
        fn at(mut req: Request<Body>, query: &str) -> Request<Body> {
            *req.uri_mut() = format!("/v1/repos/{REPO}/mcp{query}").parse().unwrap();
            req
        }
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let list = json!({ "jsonrpc": "2.0", "id": 7, "method": "tools/list", "params": {} });
        let list_at = |query: &str| {
            at(
                request(
                    Method::POST,
                    Some("t-alice"),
                    Some(&alice),
                    &[],
                    Some(&list),
                ),
                query,
            )
        };
        let full = tool_names(&send(&app, list_at("?profile=full")).await);
        assert!(full.contains("write_symbol") && full.contains("merge_branches"));
        let default = tool_names(&send(&app, list_at("")).await);
        assert!(!default.contains("write_symbol") && !default.contains("merge_branches"));
        // t-alice is Commit: no core tool needs Admin, so she sees exactly the core allowlist.
        let core = tool_names(&send(&app, list_at("?x=1&profile=core")).await);
        let expected: BTreeSet<String> = sace_mcp::tool_profiles::CORE_PROFILE_TOOLS
            .iter()
            .map(ToString::to_string)
            .collect();
        assert!(core.contains("export_pr"));
        assert_eq!(core, expected);
        assert_eq!(default, core);
        let bad = send(&app, list_at("?profile=tiny")).await;
        assert_eq!(bad.status, StatusCode::BAD_REQUEST, "{}", bad.text);
        // `head` is hidden by core, yet still callable: only the role gates tools/call.
        let head = json!({ "jsonrpc": "2.0", "id": 8, "method": "tools/call",
                           "params": { "name": "head", "arguments": {} } });
        let req = request(
            Method::POST,
            Some("t-alice"),
            Some(&alice),
            &[],
            Some(&head),
        );
        let reply = send(&app, at(req, "?profile=core")).await;
        assert_eq!(reply.status, StatusCode::OK, "{}", reply.text);
        assert_eq!(reply.tool()["ok"], true, "{}", reply.text);
    }

    #[test]
    fn tools_for_intersects_role_and_profile_under_byte_budgets() {
        use sace_mcp::tool_profiles::CORE_PROFILE_TOOLS;
        fn names(tools: &[Value]) -> Vec<String> {
            tools
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_string))
                .collect()
        }
        assert_eq!(
            super::tools_for_role(Role::Admin),
            super::tools_for(Role::Admin, ToolProfile::Full)
        );
        let admin_core = names(&super::tools_for(Role::Admin, ToolProfile::Core));
        assert_eq!(admin_core.len(), CORE_PROFILE_TOOLS.len());
        let read_core = names(&super::tools_for(Role::Read, ToolProfile::Core));
        assert!(
            read_core
                .iter()
                .all(|n| super::required_role(n) == Role::Read)
        );
        assert!(read_core.iter().any(|n| n == "read_symbols"));
        assert!(!read_core.iter().any(|n| n == "begin_tx"));
        // begin_tx keeps the server-added lease_ms parameter under every profile.
        let begin = super::tools_for(Role::Commit, ToolProfile::Core)
            .into_iter()
            .find(|t| t["name"] == "begin_tx")
            .unwrap();
        assert!(begin["inputSchema"]["properties"]["lease_ms"].is_object());
        // A profile never changes what a role may call.
        assert_eq!(super::required_role("gc_sweep"), Role::Admin);
        // Wave 1 adds apply_edits, read_neighborhood, diff_refs and export_pr; #160 adds
        // install_packages (full only).
        for (profile, budget) in [
            (ToolProfile::Full, 28_500),
            (ToolProfile::Core, 13_150),
            (ToolProfile::Graph, 7_850),
            (ToolProfile::Sgp, 2_000),
        ] {
            let bytes = json!({ "tools": super::tools_for(Role::Admin, profile) })
                .to_string()
                .len();
            println!(
                "sace-server tools/list[{profile}] (admin): {bytes} bytes (~{} tokens)",
                bytes / 4
            );
            assert!(bytes < budget, "{profile}: {bytes} >= {budget}");
        }
    }

    #[test]
    fn profile_query_parameter_overrides_the_server_default() {
        let q = super::query_tool_profile;
        assert_eq!(q(None, ToolProfile::Core), Ok(ToolProfile::Core));
        assert_eq!(q(Some("x=1"), ToolProfile::Full), Ok(ToolProfile::Full));
        assert_eq!(
            q(Some("myprofile=core"), ToolProfile::Full),
            Ok(ToolProfile::Full)
        );
        assert_eq!(
            q(Some("x=1&profile=graph"), ToolProfile::Full),
            Ok(ToolProfile::Graph)
        );
        assert_eq!(
            q(Some("profile=FULL"), ToolProfile::Core),
            Ok(ToolProfile::Full)
        );
        assert!(q(Some("profile="), ToolProfile::Full).is_err());
        assert!(q(Some("profile=lean"), ToolProfile::Full).is_err());
    }

    #[tokio::test]
    async fn initialize_session_then_role_filtered_tools_list_and_read_call() {
        let app = app();
        let reader = initialize(&app, "t-reader").await;
        let alice = initialize(&app, "t-alice").await;
        assert_ne!(reader, alice, "each initialize mints a fresh session");

        let pong = rpc(&app, "t-reader", &reader, "ping", json!({})).await;
        assert_eq!(pong.json()["result"], json!({}));

        let read_tools = tool_names(&rpc(&app, "t-reader", &reader, "tools/list", json!({})).await);
        assert!(read_tools.contains("read_symbols") && read_tools.contains("read_symbol"));
        assert!(!read_tools.contains("begin_tx") && !read_tools.contains("export_git"));
        assert!(!read_tools.contains("run_tests"), "Read must not run tests");
        let commit_tools = tool_names(&rpc(&app, "t-alice", &alice, "tools/list", json!({})).await);
        assert!(commit_tools.contains("begin_tx") && commit_tools.contains("commit"));
        assert!(commit_tools.contains("run_tests") && !commit_tools.contains("gc_sweep"));
        assert_eq!(super::required_role("run_tests"), Role::Commit);
        assert_eq!(super::required_role("export_pr"), Role::Commit);
        assert!(!read_tools.contains("export_pr"));

        let request = json!({ "dry_run": true });
        let refused = call(&app, "t-reader", &reader, "export_pr", request.clone()).await;
        assert_eq!(refused.status, StatusCode::FORBIDDEN);
        let missing_root = call(&app, "t-alice", &alice, "export_pr", request).await;
        assert_eq!(
            missing_root.tool()["result"]["error"],
            "export_pr requires a configured repo root"
        );
        for admin_only in ["export_git", "sync_from_git", "pull_from_git", "gc_sweep"] {
            assert_eq!(
                super::required_role(admin_only),
                Role::Admin,
                "{admin_only}"
            );
        }
        // #215: `run_codegen` is a commit-role tool (it never falls through to `Admin`).
        assert_eq!(super::required_role("run_codegen"), Role::Commit);

        let head = call(&app, "t-reader", &reader, "head", json!({})).await;
        assert_eq!(head.status, StatusCode::OK);
        let tool = head.tool();
        assert_eq!(tool["ok"], true, "{tool}");
        assert!(tool["result"]["commit_id"].is_string());

        let unknown = rpc(&app, "t-reader", &reader, "resources/list", json!({})).await;
        assert_eq!(unknown.json()["error"]["code"], -32601);
    }

    #[tokio::test]
    async fn initialize_instructions_carry_role_based_optimistic_coordination() {
        let app = app();
        let body = json!({
            "jsonrpc": "2.0", "id": 1, "method": "initialize",
            "params": { "protocolVersion": PROTOCOL_VERSION, "capabilities": {} },
        });
        let reply = send(
            &app,
            request(Method::POST, Some("t-alice"), None, &[], Some(&body)),
        )
        .await;
        assert_eq!(reply.status, StatusCode::OK, "{}", reply.text);
        let init = reply.json();
        let instr = init["result"]["instructions"].as_str().unwrap_or_default();
        assert!(instr.contains("you are agent `alice`"), "{instr}");
        assert!(
            instr.ends_with(sace_mcp::SACE_MCP_AGENT_INSTRUCTIONS),
            "{instr}"
        );
        for phrase in [
            "by role or goal on one shared SACE branch",
            "do NOT partition work by file or folder",
            "pre-audit",
            "Start immediately",
            "shared interfaces first",
            "reuse existing symbols on HEAD",
            "runtime shims",
            "caller validation",
            "rebase_tx",
            "Do NOT create Git worktrees",
        ] {
            assert!(instr.contains(phrase), "{phrase}: {instr}");
        }
    }

    #[test]
    fn coordination_bootstrap_summarizes_committed_configuration() {
        let parsed = sace_mcp::repo_config::ParsedRepoConfig::parse(
            r#"
[bridges.git]
tracking_ref = "upstream-main"

[tests.unit]
command = ["cargo", "test"]

[codegen.api]
command = "scripts/generate"
args = ["--check"]
allowed_output_paths = ["src/api.rs"]

[policy]
protected_paths = ["src/api.rs"]
"#,
        )
        .unwrap();
        let claims = claims("alice", Role::Commit, &[REPO]);
        for profile in [ToolProfile::Core, ToolProfile::Sgp] {
            let instructions =
                super::bootstrap_instructions(profile, REPO, &claims, 7, Some(&parsed));
            for fact in [
                "base upstream-main",
                "7 sessions",
                "Tests unit",
                "[codegen] api=scripts/generate",
                "[policy] set",
            ] {
                assert!(instructions.contains(fact), "{fact}: {instructions}");
            }
            assert!(instructions.chars().count() <= 1_200, "{instructions}");
            assert!(
                sace_mcp::token_budget::estimate_text_tokens(&instructions) < 250,
                "{instructions}"
            );
        }
    }

    #[tokio::test]
    async fn coordination_initialize_uses_profile_and_live_repo_facts() {
        let app = app();
        let body = json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize" });
        for (profile, expected, sessions) in [("sgp", "`sgp`", 1), ("core", "search_symbols", 2)] {
            let mut req = request(Method::POST, Some("t-alice"), None, &[], Some(&body));
            *req.uri_mut() = format!("/v1/repos/{REPO}/mcp?profile={profile}")
                .parse()
                .unwrap();
            let reply = send(&app, req).await.json();
            let instructions = reply["result"]["instructions"].as_str().unwrap();
            assert!(instructions.contains(expected), "{instructions}");
            assert!(instructions.contains(REPO), "{instructions}");
            assert!(instructions.contains("origin-main"), "{instructions}");
            assert!(
                instructions.contains(&format!("{sessions} sessions")),
                "{instructions}"
            );
            assert!(instructions.chars().count() <= 1_200, "{instructions}");
            assert!(
                sace_mcp::token_budget::estimate_text_tokens(instructions) < 250,
                "{instructions}"
            );
            if profile == "sgp" {
                for tool in ["begin_tx", "stage_batch", "apply_edits", "run_tests"] {
                    assert!(!instructions.contains(tool), "{instructions}");
                }
            }
        }
    }

    #[tokio::test]
    async fn coordination_branch_context_follows_the_session_and_ref() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let bob = initialize(&app, "t-bob").await;
        let created = call(
            &app,
            "t-alice",
            &alice,
            "create_branch",
            json!({ "name": "feature", "from_ref": "main" }),
        )
        .await
        .tool();
        assert_eq!(created["ok"], true, "{created}");
        let context = &created["result"]["branch_context"];
        assert_eq!(context["ref"], "feature", "{created}");
        assert_eq!(context["head_commit"], created["result"]["commit_id"]);
        assert!(
            context.get("active_sibling_sessions").is_none(),
            "{context}"
        );
        let recent = context["recent_commits"].as_array().unwrap();
        assert!((1..=3).contains(&recent.len()), "{context}");

        let begun = call(&app, "t-bob", &bob, "begin_tx", json!({ "ref": "feature" }))
            .await
            .tool();
        let context = &begun["result"]["branch_context"];
        assert_eq!(context["ref"], "feature", "{begun}");
        assert_eq!(context["active_sibling_sessions"], 1, "{begun}");

        let tx_id = begun["result"]["tx_id"].as_u64().unwrap();
        let first = call(
            &app,
            "t-bob",
            &bob,
            "sgp",
            json!({ "tx": { "tx_id": tx_id }, "steps": [{ "op": "abort" }] }),
        )
        .await
        .tool();
        assert_eq!(first["ok"], true, "{first}");
        assert_eq!(first["result"]["branch_context"]["ref"], "feature");

        for (branch, expected_context) in [("feature", false), ("main", true)] {
            let reply = call(
                &app,
                "t-bob",
                &bob,
                "sgp",
                json!({ "tx": { "ref": branch }, "steps": [{ "op": "head" }] }),
            )
            .await
            .tool();
            assert_eq!(reply["ok"], true, "{reply}");
            let context = reply["result"].get("branch_context");
            assert_eq!(context.is_some(), expected_context, "{reply}");
            if let Some(context) = context {
                assert_eq!(context["ref"], branch);
                assert!(
                    context.get("active_sibling_sessions").is_none(),
                    "{context}"
                );
            }
        }
    }

    #[tokio::test]
    async fn auth_failures_are_401_and_403_and_sessions_are_bound() {
        let app = app();
        let ping = json!({ "jsonrpc": "2.0", "id": 1, "method": "ping" });

        let anon = send(&app, request(Method::POST, None, None, &[], Some(&ping))).await;
        assert_eq!(anon.status, StatusCode::UNAUTHORIZED);
        let bad = send(
            &app,
            request(Method::POST, Some("nope"), None, &[], Some(&ping)),
        )
        .await;
        assert_eq!(bad.status, StatusCode::UNAUTHORIZED);
        let outsider = send(
            &app,
            request(Method::POST, Some("t-outsider"), None, &[], Some(&ping)),
        )
        .await;
        assert_eq!(outsider.status, StatusCode::FORBIDDEN, "repo ACL");

        let no_session = send(
            &app,
            request(Method::POST, Some("t-alice"), None, &[], Some(&ping)),
        )
        .await;
        assert_eq!(no_session.status, StatusCode::BAD_REQUEST);
        let stale = rpc(&app, "t-alice", "deadbeef", "ping", json!({})).await;
        assert_eq!(stale.status, StatusCode::NOT_FOUND);

        let reader = initialize(&app, "t-reader").await;
        let write = call(&app, "t-reader", &reader, "begin_tx", json!({})).await;
        assert_eq!(write.status, StatusCode::FORBIDDEN, "{}", write.text);
        assert_eq!(write.json()["error"]["code"], -32003);

        let alice = initialize(&app, "t-alice").await;
        let hijack = rpc(&app, "t-bob", &alice, "ping", json!({})).await;
        assert_eq!(
            hijack.status,
            StatusCode::FORBIDDEN,
            "session bound to alice"
        );
        let fs = call(&app, "t-alice", &alice, "gc_sweep", json!({})).await;
        assert_eq!(fs.status, StatusCode::FORBIDDEN, "admin-only tool");
    }

    #[tokio::test]
    async fn write_flow_pins_identity_and_tx_ownership() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let bob = initialize(&app, "t-bob").await;

        let begin = call(
            &app,
            "t-alice",
            &alice,
            "begin_tx",
            json!({ "agent_id": "mallory" }),
        )
        .await;
        let begin = begin.tool();
        assert_eq!(begin["ok"], true, "{begin}");
        assert_eq!(
            begin["result"]["agent_id"], "alice",
            "client cannot spoof the author"
        );
        let tx_id = begin["result"]["tx_id"].as_u64().unwrap();

        let staged = call(
            &app,
            "t-alice",
            &alice,
            "write_symbol",
            json!({ "tx_id": tx_id, "symbol_id": SYM, "body": "fn greet() { hello() }" }),
        )
        .await;
        assert_eq!(staged.tool()["ok"], true, "{}", staged.text);

        let stolen = call(&app, "t-bob", &bob, "commit", json!({ "tx_id": tx_id })).await;
        assert_eq!(
            stolen.status,
            StatusCode::FORBIDDEN,
            "bob cannot commit alice's tx"
        );

        let committed = call(
            &app,
            "t-alice",
            &alice,
            "commit",
            json!({ "tx_id": tx_id, "message": "greet says hello" }),
        )
        .await;
        let committed = committed.tool();
        assert_eq!(committed["ok"], true, "{committed}");
        let commit_id = committed["result"]["commit_id"]
            .as_str()
            .unwrap()
            .to_string();

        let head = call(&app, "t-bob", &bob, "head", json!({})).await.tool();
        assert_eq!(head["result"]["commit_id"], commit_id.as_str());
        assert_eq!(head["result"]["agent_id"], "alice");

        let reused = call(&app, "t-alice", &alice, "abort", json!({ "tx_id": tx_id })).await;
        assert_eq!(
            reused.status,
            StatusCode::FORBIDDEN,
            "a committed tx is released"
        );
    }

    #[tokio::test]
    async fn sgp_head_and_branch_require_the_canonical_roles() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let reader = initialize(&app, "t-reader").await;
        let branch = json!({
            "op": "branch", "action": "create", "name": "shared", "from_ref": "main",
        });
        let denied = call(
            &app,
            "t-reader",
            &reader,
            "sgp",
            json!({ "steps": [branch.clone()] }),
        )
        .await
        .tool();
        assert_eq!(denied["result"]["error"]["code"], "forbidden", "{denied}");
        let created = call(&app, "t-alice", &alice, "sgp", json!({ "steps": [branch] }))
            .await
            .tool();
        assert_eq!(created["ok"], true, "{created}");
        let discovered = call(
            &app,
            "t-reader",
            &reader,
            "sgp",
            json!({
                "tx": { "ref": "shared" },
                "steps": [{ "op": "head" }, { "op": "branch", "action": "list" }],
            }),
        )
        .await
        .tool();
        assert_eq!(discovered["ok"], true, "{discovered}");
        assert_eq!(discovered["result"]["branch_context"]["ref"], "shared");
        let steps = &discovered["result"]["steps"];
        assert_eq!(
            steps[0]["result"]["commit_id"],
            created["result"]["steps"][0]["result"]["commit_id"]
        );
        assert!(
            steps[1]["result"]["branches"]
                .as_array()
                .unwrap()
                .iter()
                .any(|branch| branch["name"] == "shared")
        );
    }

    #[tokio::test]
    async fn sgp_handles_persist_only_in_the_session_that_created_them() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let second_alice = initialize(&app, "t-alice").await;
        let bob = initialize(&app, "t-bob").await;

        let first = call(
            &app,
            "t-alice",
            &alice,
            "sgp",
            json!({ "steps": [{ "op": "read", "target": SYM }] }),
        )
        .await
        .tool();
        assert_eq!(first["ok"], true, "{first}");
        assert_eq!(
            first["result"]["steps"][0]["result"]["symbols"][0]["symbol"]["handle"], "@s1",
            "{first}"
        );

        let read_handle = json!({ "steps": [{ "op": "read", "target": "@s1" }] });
        let followup = call(&app, "t-alice", &alice, "sgp", read_handle.clone())
            .await
            .tool();
        assert_eq!(followup["ok"], true, "{followup}");
        assert_eq!(
            followup["result"]["steps"][0]["result"]["symbol_ids"],
            json!([SYM])
        );

        for (token, session) in [("t-alice", &second_alice), ("t-bob", &bob)] {
            let denied = call(&app, token, session, "sgp", read_handle.clone())
                .await
                .tool();
            assert_eq!(denied["ok"], false, "{denied}");
            assert_eq!(
                denied["result"]["error"]["code"], "unknown_handle",
                "{denied}"
            );
        }
    }

    #[tokio::test]
    async fn sgp_remembers_a_created_or_explicit_ref_across_calls() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let second_alice = initialize(&app, "t-alice").await;
        let created = call(
            &app,
            "t-alice",
            &alice,
            "sgp",
            json!({
                "steps": [{ "op": "branch", "action": "create", "name": "shared", "from_ref": "main" }],
            }),
        )
        .await
        .tool();
        assert_eq!(created["ok"], true, "{created}");
        assert_eq!(
            created["result"]["branch_context"]["ref"], "shared",
            "{created}"
        );

        let head = json!({ "steps": [{ "op": "head" }] });
        let untouched = call(&app, "t-alice", &second_alice, "sgp", head.clone())
            .await
            .tool();
        assert_eq!(
            untouched["result"]["steps"][0]["result"]["ref"], "main",
            "{untouched}"
        );

        let mut explicit = head.clone();
        explicit["tx"] = json!({ "ref": "shared" });
        let selected = call(&app, "t-alice", &second_alice, "sgp", explicit)
            .await
            .tool();
        assert_eq!(
            selected["result"]["branch_context"]["ref"], "shared",
            "{selected}"
        );

        for session in [&alice, &second_alice] {
            let followup = call(&app, "t-alice", session, "sgp", head.clone())
                .await
                .tool();
            assert_eq!(followup["ok"], true, "{followup}");
            assert_eq!(
                followup["result"]["steps"][0]["result"]["ref"], "shared",
                "{followup}"
            );
            assert!(
                followup["result"].get("branch_context").is_none(),
                "{followup}"
            );
        }
    }

    #[tokio::test]
    async fn write_file_requires_commit_role_for_direct_and_sgp_calls() {
        assert_eq!(super::required_role("write_file"), Role::Commit);

        let app = app();
        let reader = initialize(&app, "t-reader").await;
        let mut file = json!({ "path": "src/new.mock", "content": "fn new() {}" });
        let mut direct = file.clone();
        direct["tx_id"] = json!(1);
        let denied = call(&app, "t-reader", &reader, "write_file", direct).await;
        assert_eq!(denied.status, StatusCode::FORBIDDEN, "{}", denied.text);
        assert!(
            denied.json()["error"]["message"]
                .as_str()
                .is_some_and(|message| message.contains("requires role Commit")),
            "{}",
            denied.text
        );

        file["op"] = json!("write_file");
        let denied = call(&app, "t-reader", &reader, "sgp", json!({ "steps": [file] }))
            .await
            .tool();
        assert_eq!(denied["ok"], false, "{denied}");
        assert_eq!(denied["result"]["error"]["code"], "forbidden", "{denied}");
    }

    #[tokio::test]
    async fn sgp_uses_the_hosted_role_and_session() {
        let backend = seeded_mem_backend();
        backend.state.lock().unwrap().0 = McpServer::with_limits(2, 10, 256, 512);
        let app = app_with(backend);
        let alice = initialize(&app, "t-alice").await;
        let second_alice = initialize(&app, "t-alice").await;
        let bob = initialize(&app, "t-bob").await;
        let reader = initialize(&app, "t-reader").await;

        let list = json!({ "jsonrpc": "2.0", "id": 9, "method": "tools/list" });
        let mut req = request(
            Method::POST,
            Some("t-reader"),
            Some(&reader),
            &[],
            Some(&list),
        );
        *req.uri_mut() = format!("/v1/repos/{REPO}/mcp?profile=sgp").parse().unwrap();
        let listed = send(&app, req).await.json();
        let tools = listed["result"]["tools"].as_array().unwrap();
        assert_eq!(tools.len(), 1);
        assert_eq!(tools[0]["name"], "sgp");

        let explored = call(
            &app,
            "t-reader",
            &reader,
            "sgp",
            json!({ "steps": [{ "op": "read", "target": SYM }] }),
        )
        .await;
        assert_eq!(explored.status, StatusCode::OK, "{}", explored.text);
        assert_eq!(explored.tool()["ok"], true);

        for step in [
            json!({ "op": "edit", "target": SYM, "body": "fn greet() { denied() }" }),
            json!({ "op": "test", "command": "cargo", "args": ["--version"] }),
        ] {
            let denied = call(&app, "t-reader", &reader, "sgp", json!({ "steps": [step] }))
                .await
                .tool();
            assert_eq!(denied["ok"], false, "{denied}");
            assert_eq!(denied["result"]["error"]["code"], "forbidden", "{denied}");
            assert_eq!(denied["result"]["tx_alive"], false, "{denied}");
        }

        let staged = call(
            &app,
            "t-alice",
            &alice,
            "sgp",
            json!({ "steps": [{ "op": "edit", "target": SYM, "body": "fn greet() { hello() }" }] }),
        )
        .await
        .tool();
        assert_eq!(staged["ok"], true, "{staged}");
        let tx_id = staged["result"]["tx_id"].as_u64().unwrap();
        for (token, session) in [("t-alice", &second_alice), ("t-bob", &bob)] {
            let denied = call(
                &app,
                token,
                session,
                "sgp",
                json!({ "tx": { "tx_id": tx_id }, "steps": [{ "op": "abort" }] }),
            )
            .await;
            assert_eq!(denied.status, StatusCode::FORBIDDEN, "{}", denied.text);
        }

        let commit = json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": {
                "name": "sgp",
                "arguments": { "tx": { "tx_id": tx_id }, "steps": [{ "op": "commit" }] },
            },
        });
        let req = request(
            Method::POST,
            Some("t-alice"),
            Some(&alice),
            &[
                (header::ACCEPT.as_str(), "text/event-stream"),
                (IDEMPOTENCY_HEADER, "sgp-commit"),
            ],
            Some(&commit),
        );
        let streamed = send(&app, req).await;
        assert_eq!(streamed.status, StatusCode::OK, "{}", streamed.text);
        let replies = sse_messages(&streamed.text);
        let committed = super::tool_response(replies.last().unwrap()).unwrap();
        assert_eq!(committed["ok"], true, "{committed}");
        let replay = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "sgp-commit")],
                Some(&commit),
            ),
        )
        .await;
        assert_eq!(replay.tool(), committed);
        let reduced_role = send(
            &app,
            request(
                Method::POST,
                Some("t-alice-read"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "sgp-commit")],
                Some(&commit),
            ),
        )
        .await;
        assert_eq!(reduced_role.status, StatusCode::UNPROCESSABLE_ENTITY);
        // Same role, different authorization (#215): a narrower path scope or a different
        // protected grant never replays the recorded reply.
        for token in ["t-alice-narrow", "t-alice-protected"] {
            let rescoped = send(
                &app,
                request(
                    Method::POST,
                    Some(token),
                    Some(&alice),
                    &[(IDEMPOTENCY_HEADER, "sgp-commit")],
                    Some(&commit),
                ),
            )
            .await;
            assert_eq!(
                rescoped.status,
                StatusCode::UNPROCESSABLE_ENTITY,
                "{token}: {}",
                rescoped.text
            );
        }
        let head = call(&app, "t-bob", &bob, "head", json!({})).await.tool();
        assert_eq!(
            head["result"]["commit_id"],
            committed["result"]["steps"][0]["result"]["commit_id"]
        );
        assert_eq!(head["result"]["agent_id"], "alice");
        let closed = call(&app, "t-alice", &alice, "abort", json!({ "tx_id": tx_id })).await;
        assert_eq!(closed.status, StatusCode::FORBIDDEN);
    }

    #[tokio::test]
    async fn idempotency_key_replays_exactly_once() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let begin_body = json!({
            "jsonrpc": "2.0", "id": 11, "method": "tools/call",
            "params": { "name": "begin_tx", "arguments": {} },
        });
        let keyed = |id: u64, body: &Value| {
            let mut body = body.clone();
            body["id"] = json!(id);
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "begin-1")],
                Some(&body),
            )
        };
        let first = send(&app, keyed(11, &begin_body)).await;
        let retry = send(&app, keyed(12, &begin_body)).await;
        assert_eq!(retry.json()["id"], 12, "replay echoes the retry's own id");
        let tx_id = first.tool()["result"]["tx_id"].as_u64().unwrap();
        assert_eq!(
            retry.tool()["result"]["tx_id"].as_u64(),
            Some(tx_id),
            "no second tx"
        );

        let staged = call(
            &app,
            "t-alice",
            &alice,
            "write_symbol",
            json!({ "tx_id": tx_id, "symbol_id": SYM, "body": "fn greet() { 1 }" }),
        )
        .await;
        assert_eq!(staged.tool()["ok"], true, "{}", staged.text);

        let commit_body = json!({
            "jsonrpc": "2.0", "id": 21, "method": "tools/call",
            "params": { "name": "commit", "arguments": { "tx_id": tx_id } },
        });
        let commit = |id: u64| {
            let mut body = commit_body.clone();
            body["id"] = json!(id);
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "commit-1")],
                Some(&body),
            )
        };
        let c1 = send(&app, commit(21)).await.tool();
        let c2 = send(&app, commit(22)).await.tool();
        assert_eq!(c1["ok"], true, "{c1}");
        assert_eq!(c1, c2, "retried commit replays the original outcome");

        let log = call(&app, "t-alice", &alice, "log_commits", json!({}))
            .await
            .tool();
        assert_eq!(
            log["result"]["commits"].as_array().unwrap().len(),
            2,
            "root + ONE commit"
        );

        let mut other = commit_body.clone();
        other["params"]["arguments"]["message"] = json!("different");
        let mismatch = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "commit-1")],
                Some(&other),
            ),
        )
        .await;
        assert_eq!(mismatch.status, StatusCode::UNPROCESSABLE_ENTITY);
    }

    #[tokio::test]
    async fn sse_reply_framing_notification_stream_and_delete() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let bob = initialize(&app, "t-bob").await;

        let ping = json!({ "jsonrpc": "2.0", "id": 5, "method": "ping" });
        let sse = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[("accept", "text/event-stream")],
                Some(&ping),
            ),
        )
        .await;
        assert_eq!(sse.status, StatusCode::OK);
        assert!(
            sse.content_type.starts_with("text/event-stream"),
            "{}",
            sse.content_type
        );
        assert!(
            sse.text.contains("event: message\ndata: {") && sse.text.contains("\"id\":5"),
            "{}",
            sse.text
        );

        // Bob listens for server-initiated notifications on the repo.
        let stream = app
            .clone()
            .oneshot(request(
                Method::GET,
                Some("t-bob"),
                Some(&bob),
                &[("accept", "text/event-stream")],
                None,
            ))
            .await
            .unwrap();
        assert_eq!(stream.status(), StatusCode::OK);
        let mut body = stream.into_body();

        let tx_id = call(&app, "t-alice", &alice, "begin_tx", json!({}))
            .await
            .tool()["result"]["tx_id"]
            .as_u64()
            .unwrap();
        call(
            &app,
            "t-alice",
            &alice,
            "write_symbol",
            json!({ "tx_id": tx_id, "symbol_id": SYM, "body": "fn greet() { 2 }" }),
        )
        .await;
        let committed = call(&app, "t-alice", &alice, "commit", json!({ "tx_id": tx_id })).await;
        let commit_id = committed.tool()["result"]["commit_id"]
            .as_str()
            .unwrap()
            .to_string();

        let frame = body.frame().await.unwrap().unwrap().into_data().unwrap();
        let text = String::from_utf8(frame.to_vec()).unwrap();
        assert!(text.contains("notifications/message"), "{text}");
        assert!(
            text.contains(&commit_id) && text.contains("\"agent_id\":\"alice\""),
            "{text}"
        );

        // DELETE terminates bob's session: the stream ends and the id is dead.
        let hijack = send(
            &app,
            request(Method::DELETE, Some("t-alice"), Some(&bob), &[], None),
        )
        .await;
        assert_eq!(hijack.status, StatusCode::FORBIDDEN);
        let deleted = send(
            &app,
            request(Method::DELETE, Some("t-bob"), Some(&bob), &[], None),
        )
        .await;
        assert_eq!(deleted.status, StatusCode::NO_CONTENT);
        assert!(
            body.frame().await.is_none(),
            "stream closes with its session"
        );
        let dead = rpc(&app, "t-bob", &bob, "ping", json!({})).await;
        assert_eq!(dead.status, StatusCode::NOT_FOUND);
    }

    #[tokio::test]
    async fn delete_aborts_open_transactions_of_the_session() {
        let app = app();
        let alice = initialize(&app, "t-alice").await;
        let tx_id = call(&app, "t-alice", &alice, "begin_tx", json!({}))
            .await
            .tool()["result"]["tx_id"]
            .as_u64()
            .unwrap();
        let deleted = send(
            &app,
            request(Method::DELETE, Some("t-alice"), Some(&alice), &[], None),
        )
        .await;
        assert_eq!(deleted.status, StatusCode::NO_CONTENT);
        let again = initialize(&app, "t-alice").await;
        let orphan = call(&app, "t-alice", &again, "commit", json!({ "tx_id": tx_id })).await;
        assert_eq!(
            orphan.status,
            StatusCode::FORBIDDEN,
            "tx died with its session"
        );
    }
    #[tokio::test]
    async fn per_agent_session_cap_evicts_only_the_cache_and_the_oldest_session_rehydrates() {
        let backend = seeded_mem_backend();
        let open_txs = {
            let backend = Arc::clone(&backend);
            move || {
                backend
                    .state
                    .lock()
                    .unwrap()
                    .0
                    .commit_engine()
                    .active_tx_count()
            }
        };
        let app = app_with(backend);
        let bob = initialize(&app, "t-bob").await;
        let oldest = initialize(&app, "t-alice").await;
        let begun = call(&app, "t-alice", &oldest, "begin_tx", json!({})).await;
        assert_eq!(begun.tool()["ok"], json!(true));
        assert_eq!(open_txs(), 1);
        let mut newest = String::new();
        for _ in 0..super::MAX_SESSIONS_PER_AGENT {
            newest = initialize(&app, "t-alice").await;
        }
        // Alice's (MAX_SESSIONS_PER_AGENT + 1)th session evicted her oldest one from the RAM
        // cache only: its stateless token rehydrates on the next request and the (durable,
        // leased) tx it holds stays open and owned by it.
        assert_eq!(open_txs(), 1, "eviction never aborts a session's tx");
        let back = call(&app, "t-alice", &oldest, "head", json!({})).await;
        assert_eq!(back.status, StatusCode::OK, "{}", back.text);
        let tx_id = begun.tool()["result"]["tx_id"].clone();
        let aborted = call(&app, "t-alice", &oldest, "abort", json!({ "tx_id": tx_id })).await;
        assert_eq!(aborted.tool()["ok"], json!(true), "{}", aborted.text);
        assert_eq!(open_txs(), 0);
        let alive = call(&app, "t-alice", &newest, "head", json!({})).await;
        assert_eq!(alive.status, StatusCode::OK);
        // Other agents are untouched by alice's cap.
        let other = call(&app, "t-bob", &bob, "head", json!({})).await;
        assert_eq!(other.status, StatusCode::OK, "{}", other.text);
    }

    #[tokio::test]
    async fn stateless_sessions_rehydrate_after_a_restart_and_reject_forgeries() {
        use crate::session_token::{SessionKey, SessionSigner};
        let backend = seeded_backend();
        let signer = SessionSigner::new(SessionKey::from_bytes([9; 32]));
        let boot = || {
            let table = Arc::new(super::SessionTable::with_signer(signer.clone()));
            app_on(
                super::router_with_table::<TestEnv>(table),
                backend.clone(),
                super::DEFAULT_PROGRESS_INTERVAL,
            )
        };
        let before = boot();
        let alice = initialize(&before, "t-alice").await;
        drop(before);
        // "Restart": a brand-new, EMPTY session table under the same persisted key. The old
        // session id is verified and rehydrated, never answered with SESSION_NOT_FOUND.
        let after = boot();
        let head = call(&after, "t-alice", &alice, "head", json!({})).await;
        assert_eq!(head.status, StatusCode::OK, "{}", head.text);
        // The same token under another Bearer agent: refused, never silently accepted.
        let stolen = call(&after, "t-bob", &alice, "head", json!({})).await;
        assert_eq!(stolen.status, StatusCode::FORBIDDEN, "{}", stolen.text);
        // Tampered token (last tag digit flipped): unknown session.
        let mut tampered = alice.clone();
        let last = tampered.pop().unwrap();
        tampered.push(if last == '0' { '1' } else { '0' });
        let forged = call(&after, "t-alice", &tampered, "head", json!({})).await;
        assert_eq!(forged.status, StatusCode::NOT_FOUND, "{}", forged.text);
        // Signed under another key (a server whose key was regenerated): unknown session.
        let other_key = app_on(
            router::<TestEnv>(),
            backend.clone(),
            super::DEFAULT_PROGRESS_INTERVAL,
        );
        let foreign = call(&other_key, "t-alice", &alice, "head", json!({})).await;
        assert_eq!(foreign.status, StatusCode::NOT_FOUND, "{}", foreign.text);
        // DELETE tombstones the session: its token is not rehydrated again in this process.
        let deleted = send(
            &after,
            request(Method::DELETE, Some("t-alice"), Some(&alice), &[], None),
        )
        .await;
        assert_eq!(deleted.status, StatusCode::NO_CONTENT);
        let dead = call(&after, "t-alice", &alice, "head", json!({})).await;
        assert_eq!(dead.status, StatusCode::NOT_FOUND, "{}", dead.text);

        // Repo and agent binding, straight on the table (wrong repo / wrong agent = foreign).
        let t1 = super::SessionTable::with_signer(signer.clone());
        let sid = t1.create_session("alice", "repo-a", 0, None);
        let t2 = super::SessionTable::with_signer(signer.clone());
        assert_eq!(
            t2.check_session(&sid, "alice", "repo-b"),
            Err(super::SessionRefusal::Foreign)
        );
        assert_eq!(
            t2.check_session(&sid, "bob", "repo-a"),
            Err(super::SessionRefusal::Foreign)
        );
        assert_eq!(t2.session_count(), 0, "a refused token is never cached");
        assert_eq!(t2.check_session(&sid, "alice", "repo-a"), Ok(()));
        assert_eq!(t2.session_count(), 1);
    }

    #[tokio::test]
    async fn a_second_session_of_the_same_bearer_token_never_reaches_the_first_sessions_tx() {
        let app = app();
        let first = initialize(&app, "t-alice").await;
        let second = initialize(&app, "t-alice").await;
        let begun = call(&app, "t-alice", &first, "begin_tx", json!({})).await;
        let tx_id = begun.tool()["result"]["tx_id"].clone();
        // Model 20 `invNoCrossSessionAliasing`: same agent, valid token, different session.
        for (tool, args) in [
            ("preview_tx", json!({ "tx_id": tx_id })),
            ("commit", json!({ "tx_id": tx_id })),
            ("abort", json!({ "tx_id": tx_id })),
        ] {
            let stolen = call(&app, "t-alice", &second, tool, args).await;
            assert_eq!(
                stolen.status,
                StatusCode::FORBIDDEN,
                "{tool}: {}",
                stolen.text
            );
        }
        // The same Idempotency-Key in another session never replays the first session's reply.
        let key = [(IDEMPOTENCY_HEADER, "k-1")];
        let body = json!({ "jsonrpc": "2.0", "id": 9, "method": "tools/call",
                           "params": { "name": "head", "arguments": {} } });
        let a = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&first),
                &key,
                Some(&body),
            ),
        )
        .await;
        let b = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&second),
                &key,
                Some(&body),
            ),
        )
        .await;
        assert_eq!(a.status, StatusCode::OK, "{}", a.text);
        assert_eq!(b.status, StatusCode::OK, "{}", b.text);
        // The owner still holds it.
        let owned = call(&app, "t-alice", &first, "abort", json!({ "tx_id": tx_id })).await;
        assert_eq!(owned.tool()["ok"], json!(true), "{}", owned.text);
    }

    #[tokio::test]
    async fn a_swarm_of_150_sessions_for_one_agent_keeps_the_first_alive() {
        let app = app();
        let first = initialize(&app, "t-alice").await;
        let mut sessions = vec![first.clone()];
        for _ in 1..150 {
            sessions.push(initialize(&app, "t-alice").await);
        }
        let first_call = call(&app, "t-alice", &first, "head", json!({})).await;
        assert_eq!(first_call.status, StatusCode::OK, "{}", first_call.text);
        for session in &sessions {
            let alive = rpc(&app, "t-alice", session, "ping", json!({})).await;
            assert_eq!(alive.status, StatusCode::OK, "{}", alive.text);
        }
    }

    type RunGate = (
        tokio::sync::oneshot::Sender<()>,
        std::sync::mpsc::Receiver<()>,
    );

    /// Wraps [`MemBackend`]: `run_tests` sleeps `delay` and then answers; `done` flips when it
    /// returns and `runs` counts its executions.
    struct SlowBackend {
        inner: Arc<MemBackend>,
        delay: Duration,
        done: std::sync::atomic::AtomicBool,
        runs: std::sync::atomic::AtomicUsize,
        gated: Mutex<Option<RunGate>>,
    }

    impl McpBackend for SlowBackend {
        fn handle_jsonrpc(&self, session_key: &str, msg: &Value) -> Option<Value> {
            if msg.pointer("/params/name").and_then(Value::as_str) != Some("run_tests") {
                return self.inner.handle_jsonrpc(session_key, msg);
            }
            self.runs.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            let gate = self.gated.lock().unwrap().take();
            if let Some((started, release)) = gate {
                let _ = started.send(());
                release.recv_timeout(Duration::from_secs(10)).unwrap();
            }
            std::thread::sleep(self.delay);
            let text = json!({ "ok": true, "warnings": { "shown": [] },
                               "result": { "passed": true } })
            .to_string();
            self.done.store(true, std::sync::atomic::Ordering::SeqCst);
            Some(json!({ "jsonrpc": "2.0", "id": msg["id"],
                         "result": { "content": [{ "type": "text", "text": text }] } }))
        }
    }

    fn slow_backend(delay_ms: u64) -> Arc<SlowBackend> {
        Arc::new(SlowBackend {
            inner: seeded_mem_backend(),
            delay: Duration::from_millis(delay_ms),
            done: std::sync::atomic::AtomicBool::new(false),
            runs: std::sync::atomic::AtomicUsize::new(0),
            gated: Mutex::default(),
        })
    }

    fn run_tests_call(id: u64, meta: Option<Value>) -> Value {
        let mut params = json!({ "name": "run_tests", "arguments": { "command": "cargo test" } });
        if let Some(meta) = meta {
            params["_meta"] = meta;
        }
        json!({ "jsonrpc": "2.0", "id": id, "method": "tools/call", "params": params })
    }

    /// `data:` payloads of every SSE event in `text` (comments and other fields skipped).
    fn sse_messages(text: &str) -> Vec<Value> {
        text.split("\n\n")
            .filter_map(|event| {
                let data: Vec<&str> = event
                    .lines()
                    .filter_map(|line| line.strip_prefix("data: "))
                    .collect();
                (!data.is_empty()).then(|| serde_json::from_str(&data.join("\n")).unwrap())
            })
            .collect()
    }

    #[tokio::test]
    async fn progress_token_streams_progress_notifications_before_the_final_reply() {
        let backend = slow_backend(350);
        let app = app_with_interval(backend.clone(), Duration::from_millis(50));
        let alice = initialize(&app, "t-alice").await;
        let resp = app
            .clone()
            .oneshot(request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[
                    ("accept", "application/json, text/event-stream"),
                    (IDEMPOTENCY_HEADER, "stream-key-1"),
                ],
                Some(&run_tests_call(
                    11,
                    Some(json!({ "progressToken": "tok-run" })),
                )),
            ))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        assert!(
            resp.headers()[header::CONTENT_TYPE]
                .to_str()
                .unwrap()
                .starts_with("text/event-stream")
        );
        assert_eq!(resp.headers()[SESSION_HEADER].to_str().unwrap(), alice);
        let mut body = resp.into_body();
        // The first progress event arrives while the backend is still executing.
        let first = body.frame().await.unwrap().unwrap().into_data().unwrap();
        assert!(
            !backend.done.load(std::sync::atomic::Ordering::SeqCst),
            "progress must stream while the call runs"
        );
        let remaining = body.collect().await.unwrap().to_bytes();
        let text = format!(
            "{}{}",
            String::from_utf8(first.to_vec()).unwrap(),
            String::from_utf8(remaining.to_vec()).unwrap()
        );
        let messages = sse_messages(&text);
        let (last, progress) = messages.split_last().unwrap();
        assert!(progress.len() >= 2, "{text}");
        let mut previous = 0;
        for note in progress {
            assert_eq!(note["method"], "notifications/progress", "{text}");
            assert_eq!(note["params"]["progressToken"], json!("tok-run"));
            let value = note["params"]["progress"].as_u64().unwrap();
            assert!(value > previous, "progress must increase: {text}");
            previous = value;
            assert!(
                note["params"]["message"]
                    .as_str()
                    .unwrap()
                    .starts_with("run_tests running (")
            );
        }
        assert_eq!(last["id"], 11);
        let tool: Value =
            serde_json::from_str(last["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
        assert_eq!(tool["result"]["passed"], true);

        // The streamed call recorded its Idempotency-Key: a retry replays without re-running.
        let replay = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "stream-key-1")],
                Some(&run_tests_call(12, None)),
            ),
        )
        .await;
        assert_eq!(replay.status, StatusCode::OK, "{}", replay.text);
        assert_eq!(replay.json()["id"], 12);
        assert_eq!(replay.tool()["result"]["passed"], true);
        assert_eq!(backend.runs.load(std::sync::atomic::Ordering::SeqCst), 1);
    }

    #[tokio::test]
    async fn numeric_progress_tokens_echo_with_their_type() {
        let app = app_with_interval(slow_backend(200), Duration::from_millis(40));
        let alice = initialize(&app, "t-alice").await;
        let reply = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[("accept", "application/json, text/event-stream")],
                Some(&run_tests_call(3, Some(json!({ "progressToken": 42 })))),
            ),
        )
        .await;
        assert!(reply.content_type.starts_with("text/event-stream"));
        let messages = sse_messages(&reply.text);
        assert!(messages.len() >= 2, "{}", reply.text);
        assert_eq!(messages[0]["params"]["progressToken"], json!(42));
        assert_eq!(messages.last().unwrap()["id"], 3);
    }

    #[tokio::test]
    async fn calls_without_a_progress_token_keep_the_plain_json_reply() {
        let backend = slow_backend(150);
        let app = app_with_interval(backend.clone(), Duration::from_millis(20));
        let alice = initialize(&app, "t-alice").await;
        for meta in [
            None,
            Some(json!({})),
            Some(json!({ "progressToken": null })),
        ] {
            let reply = send(
                &app,
                request(
                    Method::POST,
                    Some("t-alice"),
                    Some(&alice),
                    &[("accept", "application/json, text/event-stream")],
                    Some(&run_tests_call(4, meta)),
                ),
            )
            .await;
            assert_eq!(reply.status, StatusCode::OK);
            assert!(
                reply.content_type.starts_with("application/json"),
                "{}",
                reply.content_type
            );
            assert_eq!(reply.json()["id"], 4);
            assert_eq!(reply.tool()["result"]["passed"], true);
        }
        // A progress token without SSE in `Accept` cannot stream either.
        let json_only = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[("accept", "application/json")],
                Some(&run_tests_call(5, Some(json!({ "progressToken": "t" })))),
            ),
        )
        .await;
        assert!(json_only.content_type.starts_with("application/json"));
        assert_eq!(json_only.json()["id"], 5);
    }

    #[tokio::test]
    async fn sse_only_clients_get_keepalive_comments_then_the_reply() {
        let app = app_with_interval(slow_backend(200), Duration::from_millis(40));
        let alice = initialize(&app, "t-alice").await;
        let reply = send(
            &app,
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[("accept", "text/event-stream")],
                Some(&run_tests_call(6, None)),
            ),
        )
        .await;
        assert_eq!(reply.status, StatusCode::OK);
        assert!(reply.content_type.starts_with("text/event-stream"));
        assert!(reply.text.contains(": keepalive\n\n"), "{}", reply.text);
        assert!(!reply.text.contains("notifications/progress"));
        let messages = sse_messages(&reply.text);
        assert_eq!(messages.len(), 1, "{}", reply.text);
        assert_eq!(messages[0]["id"], 6);
    }

    #[tokio::test]
    async fn streamed_calls_refused_before_execution_keep_their_http_status() {
        let backend = slow_backend(100);
        let app = app_with_interval(backend.clone(), Duration::from_millis(20));
        let reader = initialize(&app, "t-reader").await;
        let refused = send(
            &app,
            request(
                Method::POST,
                Some("t-reader"),
                Some(&reader),
                &[("accept", "application/json, text/event-stream")],
                Some(&run_tests_call(8, Some(json!({ "progressToken": "p" })))),
            ),
        )
        .await;
        assert_eq!(refused.status, StatusCode::FORBIDDEN, "{}", refused.text);
        assert!(refused.content_type.starts_with("application/json"));
        assert_eq!(refused.json()["error"]["code"], super::rpc_code::FORBIDDEN);
        assert_eq!(refused.session.as_deref(), Some(reader.as_str()));
        assert_eq!(backend.runs.load(std::sync::atomic::Ordering::SeqCst), 0);
    }

    #[tokio::test]
    async fn dropping_a_buffered_request_still_settles_its_idempotency_key() {
        let backend = slow_backend(0);
        let (started, entered) = tokio::sync::oneshot::channel();
        let (release, gate) = std::sync::mpsc::channel();
        *backend.gated.lock().unwrap() = Some((started, gate));
        let app = app_with_interval(backend.clone(), Duration::from_millis(20));
        let alice = initialize(&app, "t-alice").await;
        let keyed = |id| {
            request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &[(IDEMPOTENCY_HEADER, "abandoned-buffered")],
                Some(&run_tests_call(id, None)),
            )
        };
        let first = tokio::spawn(app.clone().oneshot(keyed(9)));
        tokio::time::timeout(Duration::from_secs(10), entered)
            .await
            .unwrap()
            .unwrap();
        first.abort();
        assert!(first.await.unwrap_err().is_cancelled());
        release.send(()).unwrap();
        let replay = tokio::time::timeout(Duration::from_secs(10), async {
            loop {
                let replay = send(&app, keyed(10)).await;
                if replay.status != StatusCode::CONFLICT {
                    break replay;
                }
                tokio::task::yield_now().await;
            }
        })
        .await
        .unwrap();
        assert_eq!(replay.status, StatusCode::OK, "{}", replay.text);
        assert_eq!(replay.tool()["result"]["passed"], true);
        assert_eq!(replay.json()["id"], 10);
        assert_eq!(backend.runs.load(std::sync::atomic::Ordering::SeqCst), 1);
    }

    #[tokio::test]
    async fn a_client_dropping_the_stream_still_settles_its_idempotency_key() {
        let backend = slow_backend(150);
        let app = app_with_interval(backend.clone(), Duration::from_millis(20));
        let alice = initialize(&app, "t-alice").await;
        let headers = [
            ("accept", "application/json, text/event-stream"),
            (IDEMPOTENCY_HEADER, "dropped-key"),
        ];
        let resp = app
            .clone()
            .oneshot(request(
                Method::POST,
                Some("t-alice"),
                Some(&alice),
                &headers,
                Some(&run_tests_call(9, Some(json!({ "progressToken": "gone" })))),
            ))
            .await
            .unwrap();
        assert_eq!(resp.status(), StatusCode::OK);
        drop(resp);
        // The detached task settles the key once the backend returns: until then a retry is
        // told the key is still in flight (409); afterwards it replays the recorded reply.
        let deadline = tokio::time::Instant::now() + Duration::from_secs(10);
        let replay = loop {
            let replay = send(
                &app,
                request(
                    Method::POST,
                    Some("t-alice"),
                    Some(&alice),
                    &[(IDEMPOTENCY_HEADER, "dropped-key")],
                    Some(&run_tests_call(10, None)),
                ),
            )
            .await;
            if replay.status != StatusCode::CONFLICT {
                break replay;
            }
            assert!(
                tokio::time::Instant::now() < deadline,
                "key never settled: {}",
                replay.text
            );
            tokio::time::sleep(Duration::from_millis(10)).await;
        };
        assert_eq!(replay.status, StatusCode::OK, "{}", replay.text);
        assert_eq!(replay.tool()["result"]["passed"], true);
        assert_eq!(
            backend.runs.load(std::sync::atomic::Ordering::SeqCst),
            1,
            "replayed, not re-run"
        );
    }

    /// Backend answering `begin_tx` with tx 5, `commit` with an expired lease and
    /// `write_symbol` with an overloaded compiler pool; counts `write_symbol` executions.
    struct RefusingBackend {
        writes: std::sync::atomic::AtomicUsize,
    }

    impl McpBackend for RefusingBackend {
        fn handle_jsonrpc(&self, _session_key: &str, msg: &Value) -> Option<Value> {
            let id = msg.get("id").cloned().unwrap_or(Value::Null);
            let tool = msg.pointer("/params/name").and_then(Value::as_str);
            Some(match tool {
                Some("begin_tx") => {
                    let text = json!({ "ok": true, "warnings": { "shown": [] },
                                       "result": { "tx_id": 5 } })
                    .to_string();
                    json!({ "jsonrpc": "2.0", "id": id,
                            "result": { "content": [{ "type": "text", "text": text }] } })
                }
                Some("commit") => json!({ "jsonrpc": "2.0", "id": id, "error": {
                    "code": super::rpc_code::LEASE_EXPIRED, "message": "lease expired" } }),
                Some("write_symbol") => {
                    self.writes
                        .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    json!({ "jsonrpc": "2.0", "id": id, "error": {
                        "code": super::rpc_code::OVERLOADED, "message": "overloaded",
                        "data": { "retry_after_secs": 3 } } })
                }
                _ => json!({ "jsonrpc": "2.0", "id": id, "result": {} }),
            })
        }
    }

    #[tokio::test]
    async fn backend_lease_expiry_and_overload_map_to_410_and_429() {
        let backend = Arc::new(RefusingBackend {
            writes: std::sync::atomic::AtomicUsize::new(0),
        });
        let app = app_with(backend.clone());
        let alice = initialize(&app, "t-alice").await;
        let begun = call(&app, "t-alice", &alice, "begin_tx", json!({})).await;
        assert_eq!(begun.tool()["result"]["tx_id"], json!(5));

        // Overloaded: 429 + Retry-After, and the Idempotency-Key is released for the retry.
        let write = json!({ "jsonrpc": "2.0", "id": 9, "method": "tools/call",
            "params": { "name": "write_symbol",
                        "arguments": { "tx_id": 5, "symbol_id": SYM, "body": "x" } } });
        for attempt in 1..=2 {
            let resp = app
                .clone()
                .oneshot(request(
                    Method::POST,
                    Some("t-alice"),
                    Some(&alice),
                    &[(IDEMPOTENCY_HEADER, "retry-me")],
                    Some(&write),
                ))
                .await
                .unwrap();
            assert_eq!(resp.status(), StatusCode::TOO_MANY_REQUESTS);
            assert_eq!(resp.headers().get(header::RETRY_AFTER).unwrap(), "3");
            assert_eq!(
                backend.writes.load(std::sync::atomic::Ordering::SeqCst),
                attempt,
                "a 429 is never replayed from the idempotency cache"
            );
        }

        // Lease expired: 410, and the dead tx is no longer owned by the session.
        let late = call(&app, "t-alice", &alice, "commit", json!({ "tx_id": 5 })).await;
        assert_eq!(late.status, StatusCode::GONE, "{}", late.text);
        assert_eq!(
            late.json()["error"]["code"],
            json!(super::rpc_code::LEASE_EXPIRED)
        );
        let after = call(&app, "t-alice", &alice, "commit", json!({ "tx_id": 5 })).await;
        assert_eq!(after.status, StatusCode::FORBIDDEN, "{}", after.text);
    }

    #[tokio::test]
    async fn production_state_verifies_real_bearer_tokens_and_fails_closed_on_repos() {
        let state = crate::AppState::new(
            crate::ServerConfig::default(),
            Arc::new(crate::auth::TokenStore::new()),
            Arc::new(crate::registry::RepoRegistry::new()),
            Arc::new(crate::metrics::ServerMetrics::new()),
        );
        let minted = state
            .auth
            .mint_token("vm-1", Role::Commit, vec![REPO.to_string()])
            .unwrap();
        let app = crate::build_router(state);
        let init = json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {} });

        let forged = send(
            &app,
            request(
                Method::POST,
                Some("sace_tok_forged"),
                None,
                &[],
                Some(&init),
            ),
        )
        .await;
        assert_eq!(forged.status, StatusCode::UNAUTHORIZED);
        let real = send(
            &app,
            request(Method::POST, Some(&minted.token), None, &[], Some(&init)),
        )
        .await;
        assert_eq!(
            real.status,
            StatusCode::NOT_FOUND,
            "unregistered repo: {}",
            real.text
        );
        assert!(real.session.is_none(), "no session for an unknown repo");
    }
    #[tokio::test]
    async fn stage_batch_is_refused_for_read_and_stages_for_commit() {
        let app = app();
        let reader = initialize(&app, "t-reader").await;
        let refused = call(
            &app,
            "t-reader",
            &reader,
            "stage_batch",
            json!({ "tx_id": 1, "ops": [] }),
        )
        .await;
        assert_eq!(refused.status, StatusCode::FORBIDDEN, "{}", refused.text);
        assert_eq!(refused.json()["error"]["code"], -32003);

        let alice = initialize(&app, "t-alice").await;
        let begin = call(&app, "t-alice", &alice, "begin_tx", json!({}))
            .await
            .tool();
        let tx_id = begin["result"]["tx_id"].as_u64().unwrap();
        let ops =
            json!([{ "op": "write_symbol", "symbol_id": SYM, "body": "fn greet() { batch() }" }]);
        let batch = call(
            &app,
            "t-alice",
            &alice,
            "stage_batch",
            json!({ "tx_id": tx_id, "ops": ops }),
        )
        .await;
        assert_eq!(batch.status, StatusCode::OK, "{}", batch.text);
        let batch = batch.tool();
        assert_eq!(batch["ok"], true, "{batch}");
        assert_eq!(batch["result"]["op_count"], 1, "{batch}");
        let committed = call(&app, "t-alice", &alice, "commit", json!({ "tx_id": tx_id }))
            .await
            .tool();
        assert_eq!(committed["ok"], true, "{committed}");
    }

    /// A real `McpServer` whose text adapter imports whole files, so `write_file` really runs.
    struct TextBackend {
        state: Mutex<(McpServer, MemoryStore)>,
    }

    impl McpBackend for TextBackend {
        fn handle_jsonrpc(&self, session_key: &str, msg: &Value) -> Option<Value> {
            let mut guard = self.state.lock().unwrap();
            let (server, store) = &mut *guard;
            let adapter = sace_adapter_text::TextAdapter::new();
            server.handle_jsonrpc(store, &adapter, session_key, msg)
        }
    }

    #[tokio::test]
    async fn hosted_write_file_commits_a_real_file_and_refuses_foreign_txs() {
        let snapshot = Snapshot::from_maps(BTreeMap::new(), BTreeMap::new());
        let (store, _root) = MemoryStore::init_with_root(snapshot, "main");
        let app = app_with(Arc::new(TextBackend {
            state: Mutex::new((McpServer::with_limits(2, 10, 16, 512), store)),
        }));
        let alice = initialize(&app, "t-alice").await;
        let bob = initialize(&app, "t-bob").await;

        let steps = json!({ "steps": [
            { "op": "write_file", "path": "notes/new.txt", "content": "fresh notes\n" },
            { "op": "commit", "message": "Add notes" },
        ] });
        let written = call(&app, "t-alice", &alice, "sgp", steps).await;
        assert_eq!(written.status, StatusCode::OK, "{}", written.text);
        let written = written.tool();
        assert_eq!(written["ok"], true, "{written}");
        let step = &written["result"]["steps"][0]["result"];
        assert_eq!(step["symbols"][0]["handle"], "@s1", "{written}");
        assert_eq!(step["paths"], json!(["notes/new.txt"]), "{written}");
        assert!(
            written["result"]["steps"][1]["result"]["commit_id"].is_string(),
            "{written}"
        );
        // The committed file reads back through the session's persistent handle.
        let read = json!({ "steps": [{ "op": "read", "target": "@s1" }] });
        let read = call(&app, "t-alice", &alice, "sgp", read).await.tool();
        let symbol = &read["result"]["steps"][0]["result"]["symbols"][0]["symbol"];
        assert_eq!(symbol["body"], "fresh notes\n", "{read}");

        // Another agent's tx, or the same agent's tx from another session, is refused.
        let begun = call(&app, "t-bob", &bob, "begin_tx", json!({}))
            .await
            .tool();
        let tx_id = begun["result"]["tx_id"].as_u64().unwrap();
        let file = json!({ "tx_id": tx_id, "path": "notes/stolen.txt", "content": "stolen\n" });
        let second_bob = initialize(&app, "t-bob").await;
        for (token, session) in [("t-alice", &alice), ("t-bob", &second_bob)] {
            let stolen = call(&app, token, session, "write_file", file.clone()).await;
            assert_eq!(stolen.status, StatusCode::FORBIDDEN, "{}", stolen.text);
            assert_eq!(stolen.json()["error"]["code"], super::rpc_code::FORBIDDEN);
        }
        let via_sgp = json!({ "tx": { "tx_id": tx_id }, "steps": [
            { "op": "write_file", "path": "notes/stolen.txt", "content": "stolen\n" },
        ] });
        let stolen = call(&app, "t-alice", &alice, "sgp", via_sgp).await;
        assert_eq!(stolen.status, StatusCode::FORBIDDEN, "{}", stolen.text);
        // The owning session still stages into its own tx.
        let owned = call(&app, "t-bob", &bob, "write_file", file).await.tool();
        assert_eq!(owned["ok"], true, "{owned}");
    }
}

#[cfg(test)]
mod branch_role_tests {
    //! RBAC of the prototype branch tools (issue #7).
    use super::*;

    #[test]
    fn branch_tools_need_read_to_list_and_commit_to_create_or_delete() {
        assert!(required_role("list_branches") == Role::Read);
        assert!(required_role("create_branch") == Role::Commit);
        assert!(required_role("delete_branch") == Role::Commit);
        let names = |role: Role| -> Vec<String> {
            tools_for_role(role)
                .iter()
                .filter_map(|t| {
                    t.get("name")
                        .and_then(Value::as_str)
                        .map(ToString::to_string)
                })
                .collect()
        };
        let read = names(Role::Read);
        assert!(read.iter().any(|n| n == "list_branches"), "{read:?}");
        assert!(
            !read
                .iter()
                .any(|n| n == "create_branch" || n == "delete_branch"),
            "{read:?}"
        );
        let commit = names(Role::Commit);
        for tool in sace_mcp::branches::BRANCH_TOOLS {
            assert!(
                commit.iter().any(|n| n == tool),
                "{tool} hidden from Commit: {commit:?}"
            );
        }
    }
}

#[cfg(test)]
mod stage_batch_role_tests {
    //! RBAC of `stage_batch` (issue #40): it stages, so it needs `Commit` like every staging tool.
    use super::*;

    #[test]
    fn stage_batch_needs_commit_and_is_hidden_from_read() {
        assert!(required_role("stage_batch") == Role::Commit);
        for op in sace_mcp::stage_batch::STAGE_BATCH_OPS {
            assert!(
                required_role(op) == Role::Commit,
                "{op} must need exactly Commit, as stage_batch does"
            );
        }
        let visible = |role: Role| {
            tools_for_role(role)
                .iter()
                .any(|t| t.get("name").and_then(Value::as_str) == Some("stage_batch"))
        };
        assert!(!visible(Role::Read), "stage_batch hidden from Read");
        assert!(visible(Role::Commit), "stage_batch listed for Commit");
        assert!(visible(Role::Admin), "stage_batch listed for Admin");
    }

    #[test]
    fn mcp_agent_instructions_forbid_worktrees_and_describe_symbol_mvcc() {
        let instr = sace_mcp::SACE_MCP_AGENT_INSTRUCTIONS;
        assert!(instr.contains("SACE MCP tools"), "{instr}");
        assert!(instr.contains("Do NOT create Git worktrees"), "{instr}");
        assert!(instr.contains("symbol-level MVCC"), "{instr}");
        assert!(instr.contains("rebase_tx"), "{instr}");
    }
}

#[cfg(test)]
mod host_boundary_role_tests {
    //! Tools that touch caller-chosen host paths stay `Admin`-only (#97).
    use super::{Role, required_role, tools_for_role};

    #[test]
    fn host_path_git_tools_need_admin_and_are_hidden_below_it() {
        let names = |role: Role| -> Vec<String> {
            tools_for_role(role)
                .iter()
                .filter_map(|t| t["name"].as_str().map(str::to_string))
                .collect()
        };
        let commit = names(Role::Commit);
        for tool in [
            "pull_from_git",
            "export_git",
            "sync_from_git",
            "slice_pr",
            "gc_sweep",
        ] {
            assert_eq!(required_role(tool), Role::Admin, "{tool}");
            assert!(
                !commit.iter().any(|n| n == tool),
                "{tool} listed for Commit"
            );
        }
        assert_eq!(required_role("run_tests"), Role::Commit);
        assert_eq!(required_role("no_such_tool"), Role::Admin);
    }
}

fn bootstrap_instructions(
    profile: ToolProfile,
    repo_id: &str,
    claims: &AgentClaims,
    session_count: usize,
    config: Option<&sace_mcp::repo_config::ParsedRepoConfig>,
) -> String {
    fn compact_fact(text: &str, limit: usize) -> String {
        let mut fact: String = text
            .chars()
            .map(|ch| if ch.is_control() { ' ' } else { ch })
            .collect();
        if fact.len() > limit {
            let mut end = limit.saturating_sub('…'.len_utf8());
            while !fact.is_char_boundary(end) {
                end -= 1;
            }
            fact.truncate(end);
            if limit >= '…'.len_utf8() {
                fact.push('…');
            }
        }
        fact
    }

    let guide = sace_mcp::instructions_for_profile(profile);
    let base_ref = config
        .and_then(|config| config.repo.git.tracking_ref.as_deref())
        .unwrap_or("origin-main");
    let (repo_limit, agent_limit, base_limit) = match profile {
        ToolProfile::Sgp => (64, 40, 48),
        ToolProfile::Core | ToolProfile::Graph | ToolProfile::Full => (24, 20, 24),
    };
    let repo = compact_fact(repo_id, repo_limit);
    let agent = compact_fact(&claims.agent_id, agent_limit);
    let base = compact_fact(base_ref, base_limit);
    let mut facts = format!(
        "{repo} base {base}, you are agent `{agent}` ({:?}). {session_count} sessions.",
        claims.role
    );
    if let Some(config) = config {
        if config.repo.policy != sace_model::RepoPolicy::default() {
            facts.push_str(" [policy] set.");
        }
        if !config.repo.tests.is_empty() {
            let suites = config
                .repo
                .tests
                .keys()
                .map(String::as_str)
                .collect::<Vec<_>>();
            facts.push_str(" Tests ");
            facts.push_str(&compact_fact(&suites.join(", "), 48));
            facts.push('.');
        }
        if !config.codegen.is_empty() {
            let commands = config
                .codegen
                .iter()
                .map(|(name, spec)| format!("{name}={}", spec.command))
                .collect::<Vec<_>>();
            facts.push_str(" [codegen] ");
            facts.push_str(&compact_fact(&commands.join(", "), 68));
            facts.push('.');
        }
    }
    let budget = 249 * sace_mcp::token_budget::DEFAULT_BYTES_PER_TOKEN;
    let facts = compact_fact(&facts, budget.saturating_sub(guide.len() + 1));
    format!("{facts} {guide}")
}

/// Current branch state, with an atomic once-per-session SGP delivery flag.
fn branch_context<E>(ctx: &CallCtx<E>, ref_name: &str, first_sgp: bool) -> Option<Value> {
    if first_sgp
        && ctx
            .table
            .lock()
            .sessions
            .get(&ctx.session_id)?
            .branches
            .get(ref_name)
            == Some(&true)
    {
        return None;
    }
    let read = |tool: &str, arguments: Value| {
        let query = json!({
            "jsonrpc": "2.0", "id": null, "method": "tools/call",
            "params": { "name": tool, "arguments": arguments },
        });
        let reply =
            ctx.backend
                .handle_authenticated_jsonrpc(&ctx.session_id, &query, &ctx.claims)?;
        tool_response(&reply)
    };
    let resolved = read("head", json!({ "ref": ref_name }))?;
    if resolved.pointer("/result/resolved_from")?.as_str()? != "ref" {
        return None;
    }
    let head = resolved.pointer("/result/commit_id")?.as_str()?;
    let history = read("log_commits", json!({ "ref": head, "limit": 3 }));
    let recent: Vec<_> = history
        .as_ref()
        .and_then(|history| history.pointer("/result/commits")?.as_array())
        .into_iter()
        .flatten()
        .take(3)
        .filter_map(|commit| {
            let id = commit["commit_id"].as_str()?;
            let message = commit["message"].as_str().unwrap_or_default();
            let message: String = message
                .lines()
                .next()
                .unwrap_or_default()
                .chars()
                .take(80)
                .collect();
            let mut summary = json!({ "commit_id": id });
            if !message.is_empty() {
                summary["message"] = json!(message);
            }
            Some(summary)
        })
        .collect();

    let siblings = {
        let mut table = ctx.table.lock();
        let session = table.sessions.get_mut(&ctx.session_id)?;
        let delivered = session.branches.entry(ref_name.to_owned()).or_default();
        if first_sgp && std::mem::replace(delivered, true) {
            return None;
        }
        table
            .sessions
            .iter()
            .filter(|(id, session)| {
                *id != &ctx.session_id
                    && session.repo_id == ctx.repo_id
                    && session.branches.contains_key(ref_name)
            })
            .count()
    };
    let mut context = json!({ "ref": ref_name, "head_commit": head });
    if !recent.is_empty() {
        context["recent_commits"] = json!(recent);
    }
    if siblings > 0 {
        context["active_sibling_sessions"] = json!(siblings);
    }
    Some(context)
}

fn execute_backend_tool<E>(ctx: &CallCtx<E>, msg: &Value) -> Option<Value> {
    let mut reply =
        Arc::clone(&ctx.backend).handle_hosted_jsonrpc(&ctx.session_id, msg, &ctx.claims)?;
    let args = &msg["params"]["arguments"];
    let ref_name = match msg["params"]["name"].as_str() {
        Some("begin_tx") => Some(args["ref"].as_str().unwrap_or("main")),
        Some("create_branch") => args["name"].as_str(),
        _ => None,
    };
    if let Some(ref_name) = ref_name
        && let Some(mut response) = tool_response(&reply)
        && response["ok"] == true
        && let Some(result) = response.get_mut("result").and_then(Value::as_object_mut)
        && let Some(context) = branch_context(ctx, ref_name, false)
    {
        result.insert("branch_context".into(), context);
        reply["result"]["content"][0]["text"] = Value::String(response.to_string());
    }
    Some(reply)
}

/// Generation of SACE's own MCP wire contract (session ids, `Idempotency-Key`, streamed
/// progress, error codes) on top of [`PROTOCOL_VERSION`], reported in the `initialize` result's
/// `_meta` under [`META_SACE_PROTOCOL`]. Bump it whenever an older `sace-server proxy` could no
/// longer talk to this server correctly: a proxy fails fast on `initialize` when it differs.
pub const SACE_PROTOCOL_VERSION: u64 = 1;

/// `initialize` result `_meta` key carrying [`SACE_PROTOCOL_VERSION`].
pub const META_SACE_PROTOCOL: &str = "dev.sace/protocol";

/// `initialize` result `_meta` key carrying the server's build version (`CARGO_PKG_VERSION`).
pub const META_SACE_BUILD: &str = "dev.sace/build";
