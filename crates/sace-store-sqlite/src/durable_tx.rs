//! Durable lease-backed transaction rows (`active_txs`) and the HTTP idempotency cache
//! (`idempotency_keys`) backing `sace-server`'s `DurableTxStore`.
//!
//! Lease boundary, used by EVERY query below: a tx is alive iff `lease_expires_at_ms > now_ms`
//! and reapable iff `lease_expires_at_ms <= now_ms`.
//!
//! Pin ownership: every `active_txs` row owns exactly one GC pin
//! `gc_pins(pin_id = tx_id, snapshot_id = base_snapshot_id)`. The row and its pin are inserted,
//! moved and deleted in ONE `SQLite` transaction, so a crash can never leave a live tx unpinned
//! (GC safety, `models/gc.qnt`) nor a deleted / reaped tx still pinned (no leaked pins).

use crate::{SqliteStore, backend};
use rusqlite::{Connection, OptionalExtension, Row, TransactionBehavior, params};
use sace_engine::StoreError;

/// `idempotency_keys.status_code` of a reservation whose request is still running. Real HTTP
/// statuses are `100..=599`, so this marker can never collide with a recorded response.
pub const IDEMPOTENCY_PENDING_STATUS: u16 = 0;

/// One durable leased transaction row of `active_txs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActiveTxRow {
    pub tx_id: String,
    pub agent_id: String,
    pub base_snapshot_id: String,
    pub tx_version: u64,
    pub staged_json: Vec<u8>,
    pub lease_expires_at_ms: u64,
    pub created_at_ms: u64,
    pub updated_at_ms: u64,
}

/// A transaction removed by [`SqliteStore::reap_expired_txs`] (its GC pin is already released).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpiredTx {
    pub tx_id: String,
    pub agent_id: String,
    pub base_snapshot_id: String,
    pub lease_expires_at_ms: u64,
}

/// Result of a conditional (owner / version / lease checked) `active_txs` update.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TxCasOutcome {
    /// The row was updated; carries the row as stored after the update.
    Updated(ActiveTxRow),
    NotFound,
    WrongOwner,
    /// `lease_expires_at_ms <= now_ms`: the lease is dead even if the reaper has not run yet.
    LeaseExpired {
        lease_expires_at_ms: u64,
    },
    VersionMismatch {
        actual: u64,
    },
}

/// One `idempotency_keys` row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdempotencyRecord {
    pub agent_id: String,
    pub idem_key: String,
    pub request_hash: String,
    /// [`IDEMPOTENCY_PENDING_STATUS`] while the reserving request is still running.
    pub status_code: u16,
    pub response_json: String,
    pub created_at_ms: u64,
}

impl IdempotencyRecord {
    pub fn is_pending(&self) -> bool {
        self.status_code == IDEMPOTENCY_PENDING_STATUS
    }
}

/// Backward-compatible (`IF NOT EXISTS`) schema for the durable tx & idempotency tables.
pub(crate) fn init_schema(conn: &Connection) -> Result<(), StoreError> {
    conn.execute_batch(
        r"
        -- Durable lease-backed HTTP transactions (one GC pin per row, pin_id = tx_id)
        CREATE TABLE IF NOT EXISTS active_txs (
            tx_id               TEXT PRIMARY KEY,
            agent_id            TEXT NOT NULL,
            base_snapshot_id    TEXT NOT NULL,
            tx_version          INTEGER NOT NULL,
            staged_json         BLOB NOT NULL,
            lease_expires_at_ms INTEGER NOT NULL,
            created_at_ms       INTEGER NOT NULL,
            updated_at_ms       INTEGER NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_active_txs_lease ON active_txs(lease_expires_at_ms);
        CREATE INDEX IF NOT EXISTS idx_active_txs_agent ON active_txs(agent_id);

        -- Exactly-once HTTP responses keyed by (agent, Idempotency-Key)
        CREATE TABLE IF NOT EXISTS idempotency_keys (
            agent_id      TEXT NOT NULL,
            idem_key      TEXT NOT NULL,
            request_hash  TEXT NOT NULL,
            status_code   INTEGER NOT NULL,
            response_json TEXT NOT NULL,
            created_at_ms INTEGER NOT NULL,
            PRIMARY KEY (agent_id, idem_key)
        ) WITHOUT ROWID;
        CREATE INDEX IF NOT EXISTS idx_idempotency_created ON idempotency_keys(created_at_ms);

        -- Crash-durable monotonic MCP `tx_id` sequence (ONE row; never reset, never decreases)
        CREATE TABLE IF NOT EXISTS mcp_tx_seq (
            id         INTEGER PRIMARY KEY CHECK (id = 1),
            next_tx_id INTEGER NOT NULL
        );
        INSERT OR IGNORE INTO mcp_tx_seq(id, next_tx_id) VALUES (1, 1);

        -- One row per issued MCP `tx_id`: its (agent, session) owner, the durable lease row it is
        -- linked to and the serialized staged tx (rows are tombstoned, never reused)
        CREATE TABLE IF NOT EXISTS mcp_txs (
            engine_tx_id     INTEGER PRIMARY KEY,
            agent_id         TEXT NOT NULL,
            session_id       TEXT NOT NULL,
            ref_name         TEXT NOT NULL,
            base_snapshot_id TEXT NOT NULL,
            durable_tx_id    TEXT NOT NULL,
            lease_ms         INTEGER NOT NULL,
            state            TEXT NOT NULL,
            staged_tx        BLOB NOT NULL,
            staged_version   INTEGER NOT NULL,
            created_at_ms    INTEGER NOT NULL,
            updated_at_ms    INTEGER NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_mcp_txs_state ON mcp_txs(state, updated_at_ms);
        ",
    )
    .map_err(|e| StoreError::Backend(format!("durable tx schema init failed: {e}")))
}

pub(crate) fn to_sql_int(v: u64) -> Result<i64, StoreError> {
    i64::try_from(v).map_err(|_| StoreError::Backend(format!("value {v} exceeds SQLite INTEGER")))
}

pub(crate) fn from_sql_int(v: i64) -> Result<u64, StoreError> {
    u64::try_from(v).map_err(|_| StoreError::Backend(format!("negative stored value {v}")))
}

const ACTIVE_TX_COLUMNS: &str = "tx_id, agent_id, base_snapshot_id, tx_version, staged_json, \
     lease_expires_at_ms, created_at_ms, updated_at_ms";

/// Raw `active_txs` row as `SQLite` returns it (signed integers), converted by [`Self::decode`].
struct RawActiveTx {
    tx_id: String,
    agent_id: String,
    base_snapshot_id: String,
    tx_version: i64,
    staged_json: Vec<u8>,
    lease_expires_at_ms: i64,
    created_at_ms: i64,
    updated_at_ms: i64,
}

impl RawActiveTx {
    fn from_row(r: &Row<'_>) -> rusqlite::Result<Self> {
        Ok(Self {
            tx_id: r.get(0)?,
            agent_id: r.get(1)?,
            base_snapshot_id: r.get(2)?,
            tx_version: r.get(3)?,
            staged_json: r.get(4)?,
            lease_expires_at_ms: r.get(5)?,
            created_at_ms: r.get(6)?,
            updated_at_ms: r.get(7)?,
        })
    }

    fn decode(self) -> Result<ActiveTxRow, StoreError> {
        Ok(ActiveTxRow {
            tx_id: self.tx_id,
            agent_id: self.agent_id,
            base_snapshot_id: self.base_snapshot_id,
            tx_version: from_sql_int(self.tx_version)?,
            staged_json: self.staged_json,
            lease_expires_at_ms: from_sql_int(self.lease_expires_at_ms)?,
            created_at_ms: from_sql_int(self.created_at_ms)?,
            updated_at_ms: from_sql_int(self.updated_at_ms)?,
        })
    }
}

fn select_active_tx(conn: &Connection, tx_id: &str) -> Result<Option<ActiveTxRow>, StoreError> {
    conn.query_row(
        &format!("SELECT {ACTIVE_TX_COLUMNS} FROM active_txs WHERE tx_id = ?1"),
        params![tx_id],
        RawActiveTx::from_row,
    )
    .optional()
    .map_err(backend)?
    .map(RawActiveTx::decode)
    .transpose()
}

/// Explain why a conditional update matched no row. Order: missing, owner, lease, version.
fn classify_miss(
    conn: &Connection,
    tx_id: &str,
    agent_id: Option<&str>,
    now_ms: u64,
) -> Result<TxCasOutcome, StoreError> {
    let Some(row) = select_active_tx(conn, tx_id)? else {
        return Ok(TxCasOutcome::NotFound);
    };
    if agent_id.is_some_and(|a| a != row.agent_id) {
        return Ok(TxCasOutcome::WrongOwner);
    }
    if row.lease_expires_at_ms <= now_ms {
        return Ok(TxCasOutcome::LeaseExpired {
            lease_expires_at_ms: row.lease_expires_at_ms,
        });
    }
    // Owner and lease hold, so the version differed (or a writer on another connection changed
    // the row in between): report the version actually stored.
    Ok(TxCasOutcome::VersionMismatch {
        actual: row.tx_version,
    })
}

fn select_idempotency(
    conn: &Connection,
    agent_id: &str,
    idem_key: &str,
) -> Result<Option<IdempotencyRecord>, StoreError> {
    let raw = conn
        .query_row(
            "SELECT request_hash, status_code, response_json, created_at_ms \
             FROM idempotency_keys WHERE agent_id = ?1 AND idem_key = ?2",
            params![agent_id, idem_key],
            |r| {
                Ok((
                    r.get::<_, String>(0)?,
                    r.get::<_, i64>(1)?,
                    r.get::<_, String>(2)?,
                    r.get::<_, i64>(3)?,
                ))
            },
        )
        .optional()
        .map_err(backend)?;
    let Some((request_hash, status, response_json, created)) = raw else {
        return Ok(None);
    };
    let status_code = u16::try_from(status)
        .map_err(|_| StoreError::Backend(format!("stored status code {status} out of range")))?;
    Ok(Some(IdempotencyRecord {
        agent_id: agent_id.to_string(),
        idem_key: idem_key.to_string(),
        request_hash,
        status_code,
        response_json,
        created_at_ms: from_sql_int(created)?,
    }))
}

/// Durable lease-backed transaction & idempotency API. Every method takes `&self` (the store is
/// shared as `Arc<SqliteStore>` by the HTTP server) and runs under the writer connection lock.
impl SqliteStore {
    /// Insert a NEW tx row and its GC pin atomically. Returns `false` (and changes nothing) when
    /// `tx_id` already exists, so a hash collision can never overwrite a live transaction.
    pub fn insert_active_tx(&self, row: &ActiveTxRow) -> Result<bool, StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(backend)?;
        let inserted = tx
            .execute(
                &format!(
                    "INSERT OR IGNORE INTO active_txs({ACTIVE_TX_COLUMNS}) \
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
                ),
                params![
                    row.tx_id,
                    row.agent_id,
                    row.base_snapshot_id,
                    to_sql_int(row.tx_version)?,
                    row.staged_json,
                    to_sql_int(row.lease_expires_at_ms)?,
                    to_sql_int(row.created_at_ms)?,
                    to_sql_int(row.updated_at_ms)?,
                ],
            )
            .map_err(backend)?;
        if inserted == 0 {
            return Ok(false);
        }
        tx.execute(
            "INSERT OR IGNORE INTO gc_pins(pin_id, snapshot_id) VALUES (?1, ?2)",
            params![row.tx_id, row.base_snapshot_id],
        )
        .map_err(backend)?;
        tx.commit().map_err(backend)?;
        Ok(true)
    }

    /// Insert or fully replace a tx row (e.g. after a rebase moved `base_snapshot_id`). Its GC pin
    /// is moved to the new base in the same transaction (`narrow_pin` semantics).
    pub fn upsert_active_tx(&self, row: &ActiveTxRow) -> Result<(), StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(backend)?;
        tx.execute(
            &format!(
                "INSERT INTO active_txs({ACTIVE_TX_COLUMNS}) VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8) \
                 ON CONFLICT(tx_id) DO UPDATE SET agent_id = excluded.agent_id, \
                 base_snapshot_id = excluded.base_snapshot_id, tx_version = excluded.tx_version, \
                 staged_json = excluded.staged_json, \
                 lease_expires_at_ms = excluded.lease_expires_at_ms, \
                 updated_at_ms = excluded.updated_at_ms"
            ),
            params![
                row.tx_id,
                row.agent_id,
                row.base_snapshot_id,
                to_sql_int(row.tx_version)?,
                row.staged_json,
                to_sql_int(row.lease_expires_at_ms)?,
                to_sql_int(row.created_at_ms)?,
                to_sql_int(row.updated_at_ms)?,
            ],
        )
        .map_err(backend)?;
        // Pin the new base BEFORE dropping the old one (one tx: never a moment unpinned).
        tx.execute(
            "INSERT OR IGNORE INTO gc_pins(pin_id, snapshot_id) VALUES (?1, ?2)",
            params![row.tx_id, row.base_snapshot_id],
        )
        .map_err(backend)?;
        let moved = tx
            .execute(
                "DELETE FROM gc_pins WHERE pin_id = ?1 AND snapshot_id != ?2",
                params![row.tx_id, row.base_snapshot_id],
            )
            .map_err(backend)?;
        if moved > 0 {
            SqliteStore::prune_pinned_indexes_in_tx(&tx)?;
        }
        tx.commit().map_err(backend)
    }

    /// Replace the staged payload iff the row exists, `tx_version == expected_version` AND the
    /// lease is alive (`lease_expires_at_ms > now_ms`); bumps `tx_version` by one.
    pub fn cas_update_active_tx(
        &self,
        tx_id: &str,
        expected_version: u64,
        staged_json: &[u8],
        now_ms: u64,
    ) -> Result<TxCasOutcome, StoreError> {
        let conn = self.conn();
        let now = to_sql_int(now_ms)?;
        let changed = conn
            .execute(
                "UPDATE active_txs SET staged_json = ?1, tx_version = tx_version + 1, \
                 updated_at_ms = ?2 \
                 WHERE tx_id = ?3 AND tx_version = ?4 AND lease_expires_at_ms > ?2",
                params![staged_json, now, tx_id, to_sql_int(expected_version)?],
            )
            .map_err(backend)?;
        if changed == 0 {
            return classify_miss(&conn, tx_id, None, now_ms);
        }
        match select_active_tx(&conn, tx_id)? {
            Some(row) => Ok(TxCasOutcome::Updated(row)),
            None => Ok(TxCasOutcome::NotFound),
        }
    }

    /// Heartbeat (`renew` of Model 17, `proofs/SACE/NetworkTxServer.lean`): set an ALIVE lease
    /// owned by `agent_id` to `new_expires_at_ms`. Does NOT bump `tx_version` and never revives
    /// an expired lease (`lease_expires_at_ms <= now_ms` rows are left untouched).
    pub fn extend_active_tx_lease(
        &self,
        tx_id: &str,
        agent_id: &str,
        new_expires_at_ms: u64,
        now_ms: u64,
    ) -> Result<TxCasOutcome, StoreError> {
        let conn = self.conn();
        let now = to_sql_int(now_ms)?;
        let changed = conn
            .execute(
                "UPDATE active_txs SET lease_expires_at_ms = ?1, \
                 updated_at_ms = ?2 \
                 WHERE tx_id = ?3 AND agent_id = ?4 AND lease_expires_at_ms > ?2",
                params![to_sql_int(new_expires_at_ms)?, now, tx_id, agent_id],
            )
            .map_err(backend)?;
        if changed == 0 {
            return classify_miss(&conn, tx_id, Some(agent_id), now_ms);
        }
        match select_active_tx(&conn, tx_id)? {
            Some(row) => Ok(TxCasOutcome::Updated(row)),
            None => Ok(TxCasOutcome::NotFound),
        }
    }

    /// The tx row, alive or expired-but-not-yet-reaped (callers check the lease).
    pub fn get_active_tx(&self, tx_id: &str) -> Result<Option<ActiveTxRow>, StoreError> {
        select_active_tx(&self.conn(), tx_id)
    }

    /// Delete a tx row AND release its GC pin atomically. With `agent_id`, only that owner's row
    /// is deleted. Returns the deleted row (`None`: absent or owned by someone else).
    pub fn delete_active_tx(
        &self,
        tx_id: &str,
        agent_id: Option<&str>,
    ) -> Result<Option<ActiveTxRow>, StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(backend)?;
        let Some(row) = select_active_tx(&tx, tx_id)? else {
            return Ok(None);
        };
        if agent_id.is_some_and(|a| a != row.agent_id) {
            return Ok(None);
        }
        tx.execute("DELETE FROM active_txs WHERE tx_id = ?1", params![tx_id])
            .map_err(backend)?;
        tx.execute("DELETE FROM gc_pins WHERE pin_id = ?1", params![tx_id])
            .map_err(backend)?;
        // The read index kept only for this tx's pin goes with it (#284).
        SqliteStore::prune_pinned_indexes_in_tx(&tx)?;
        tx.commit().map_err(backend)?;
        Ok(Some(row))
    }

    /// Atomically delete every tx whose lease is dead (`lease_expires_at_ms <= now_ms`) AND
    /// release all of their GC pins, in one IMMEDIATE transaction.
    pub fn reap_expired_txs(&self, now_ms: u64) -> Result<Vec<ExpiredTx>, StoreError> {
        let now = to_sql_int(now_ms)?;
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(backend)?;
        let raw: Vec<(String, String, String, i64)> = {
            let mut stmt = tx
                .prepare(
                    "SELECT tx_id, agent_id, base_snapshot_id, lease_expires_at_ms \
                     FROM active_txs WHERE lease_expires_at_ms <= ?1 ORDER BY tx_id",
                )
                .map_err(backend)?;
            stmt.query_map(params![now], |r| {
                Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?))
            })
            .map_err(backend)?
            .collect::<rusqlite::Result<_>>()
            .map_err(backend)?
        };
        if raw.is_empty() {
            return Ok(Vec::new());
        }
        let mut expired = Vec::with_capacity(raw.len());
        for (tx_id, agent_id, base_snapshot_id, lease) in raw {
            tx.execute("DELETE FROM gc_pins WHERE pin_id = ?1", params![tx_id])
                .map_err(backend)?;
            expired.push(ExpiredTx {
                tx_id,
                agent_id,
                base_snapshot_id,
                lease_expires_at_ms: from_sql_int(lease)?,
            });
        }
        tx.execute(
            "DELETE FROM active_txs WHERE lease_expires_at_ms <= ?1",
            params![now],
        )
        .map_err(backend)?;
        // Read indexes kept only for the reaped pins go with them (#284).
        SqliteStore::prune_pinned_indexes_in_tx(&tx)?;
        tx.commit().map_err(backend)?;
        Ok(expired)
    }

    /// Every tx row (optionally one agent's), oldest first.
    pub fn list_active_txs(&self, agent_id: Option<&str>) -> Result<Vec<ActiveTxRow>, StoreError> {
        let conn = self.conn();
        let mut stmt = conn
            .prepare(&format!(
                "SELECT {ACTIVE_TX_COLUMNS} FROM active_txs \
                 WHERE ?1 IS NULL OR agent_id = ?1 ORDER BY created_at_ms, tx_id"
            ))
            .map_err(backend)?;
        let raw = stmt
            .query_map(params![agent_id], RawActiveTx::from_row)
            .map_err(backend)?
            .collect::<rusqlite::Result<Vec<_>>>()
            .map_err(backend)?;
        raw.into_iter().map(RawActiveTx::decode).collect()
    }

    /// The stored idempotency record (final or pending) for `(agent_id, idem_key)`.
    pub fn check_idempotency(
        &self,
        agent_id: &str,
        idem_key: &str,
    ) -> Result<Option<IdempotencyRecord>, StoreError> {
        select_idempotency(&self.conn(), agent_id, idem_key)
    }

    /// Claim `(agent_id, idem_key)` with a pending marker. `Ok(None)`: the caller now owns the
    /// key and must [`Self::record_idempotency`] or [`Self::release_idempotency`]. `Ok(Some(r))`:
    /// someone already holds it (pending or final) and `r` is their record.
    pub fn reserve_idempotency(
        &self,
        agent_id: &str,
        idem_key: &str,
        request_hash: &str,
        now_ms: u64,
    ) -> Result<Option<IdempotencyRecord>, StoreError> {
        let conn = self.conn();
        let inserted = conn
            .execute(
                "INSERT OR IGNORE INTO idempotency_keys\
                 (agent_id, idem_key, request_hash, status_code, response_json, created_at_ms) \
                 VALUES (?1, ?2, ?3, ?4, '', ?5)",
                params![
                    agent_id,
                    idem_key,
                    request_hash,
                    IDEMPOTENCY_PENDING_STATUS,
                    to_sql_int(now_ms)?
                ],
            )
            .map_err(backend)?;
        if inserted == 1 {
            return Ok(None);
        }
        select_idempotency(&conn, agent_id, idem_key)
    }

    /// Record the final response. First writer wins: an existing FINAL record (or one for a
    /// different `request_hash`) is never overwritten; only a matching pending reservation is
    /// finalized. Returns the record as stored.
    pub fn record_idempotency(
        &self,
        record: &IdempotencyRecord,
    ) -> Result<IdempotencyRecord, StoreError> {
        let conn = self.conn();
        conn.execute(
            "INSERT INTO idempotency_keys\
             (agent_id, idem_key, request_hash, status_code, response_json, created_at_ms) \
             VALUES (?1, ?2, ?3, ?4, ?5, ?6) \
             ON CONFLICT(agent_id, idem_key) DO UPDATE SET \
             status_code = excluded.status_code, response_json = excluded.response_json \
             WHERE idempotency_keys.status_code = ?7 \
             AND idempotency_keys.request_hash = excluded.request_hash",
            params![
                record.agent_id,
                record.idem_key,
                record.request_hash,
                record.status_code,
                record.response_json,
                to_sql_int(record.created_at_ms)?,
                IDEMPOTENCY_PENDING_STATUS,
            ],
        )
        .map_err(backend)?;
        select_idempotency(&conn, &record.agent_id, &record.idem_key)?.ok_or_else(|| {
            StoreError::Backend(format!(
                "idempotency record {}/{} vanished after write",
                record.agent_id, record.idem_key
            ))
        })
    }

    /// Drop a still-pending reservation (the request failed before producing a response) so a
    /// retry can run. Final records are never released. Returns whether a row was removed.
    pub fn release_idempotency(
        &self,
        agent_id: &str,
        idem_key: &str,
        request_hash: &str,
    ) -> Result<bool, StoreError> {
        let removed = self
            .conn()
            .execute(
                "DELETE FROM idempotency_keys WHERE agent_id = ?1 AND idem_key = ?2 \
                 AND request_hash = ?3 AND status_code = ?4",
                params![agent_id, idem_key, request_hash, IDEMPOTENCY_PENDING_STATUS],
            )
            .map_err(backend)?;
        Ok(removed > 0)
    }

    /// Delete every idempotency record (final or abandoned pending) created before
    /// `older_than_ms`. Returns the number removed.
    pub fn prune_idempotency(&self, older_than_ms: u64) -> Result<usize, StoreError> {
        self.conn()
            .execute(
                "DELETE FROM idempotency_keys WHERE created_at_ms < ?1",
                params![to_sql_int(older_than_ms)?],
            )
            .map_err(backend)
    }
}

/// Lifecycle of one issued MCP `tx_id` (`mcp_txs.state`). Only `Open` rows are hydrated after a
/// restart; every other state is a tombstone, so the id is never issued again.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum McpTxState {
    Open,
    /// A commit is in flight. A crash in this state leaves the outcome unknown (the commit may
    /// or may not have landed), so recovery never re-opens the tx: at most one commit per tx.
    Committing,
    Committed,
    Aborted,
    /// The durable lease lapsed (or its row was reaped): every later call answers `410 Gone`.
    Expired,
}

impl McpTxState {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Open => "open",
            Self::Committing => "committing",
            Self::Committed => "committed",
            Self::Aborted => "aborted",
            Self::Expired => "expired",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "open" => Some(Self::Open),
            "committing" => Some(Self::Committing),
            "committed" => Some(Self::Committed),
            "aborted" => Some(Self::Aborted),
            "expired" => Some(Self::Expired),
            _ => None,
        }
    }
}

/// One `mcp_txs` row: an issued MCP `tx_id` bound to the `(agent_id, session_id)` that opened
/// it, linked to its leased `active_txs` row (`durable_tx_id`), with the serialized staged tx.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct McpTxRow {
    pub engine_tx_id: u64,
    pub agent_id: String,
    pub session_id: String,
    pub ref_name: String,
    pub base_snapshot_id: String,
    pub durable_tx_id: String,
    pub lease_ms: u64,
    pub state: McpTxState,
    /// Host-serialized staged transaction (opaque to the store).
    pub staged_tx: Vec<u8>,
    /// Bumped by every [`SqliteStore::save_mcp_tx_staged`].
    pub staged_version: u64,
    pub created_at_ms: u64,
    pub updated_at_ms: u64,
}

const MCP_TX_COLUMNS: &str = "engine_tx_id, agent_id, session_id, ref_name, base_snapshot_id, \
     durable_tx_id, lease_ms, state, staged_tx, staged_version, created_at_ms, updated_at_ms";

/// Raw `mcp_txs` row as `SQLite` returns it, converted by [`Self::decode`].
struct RawMcpTx {
    engine_tx_id: i64,
    agent_id: String,
    session_id: String,
    ref_name: String,
    base_snapshot_id: String,
    durable_tx_id: String,
    lease_ms: i64,
    state: String,
    staged_tx: Vec<u8>,
    staged_version: i64,
    created_at_ms: i64,
    updated_at_ms: i64,
}

impl RawMcpTx {
    fn from_row(r: &Row<'_>) -> rusqlite::Result<Self> {
        Ok(Self {
            engine_tx_id: r.get(0)?,
            agent_id: r.get(1)?,
            session_id: r.get(2)?,
            ref_name: r.get(3)?,
            base_snapshot_id: r.get(4)?,
            durable_tx_id: r.get(5)?,
            lease_ms: r.get(6)?,
            state: r.get(7)?,
            staged_tx: r.get(8)?,
            staged_version: r.get(9)?,
            created_at_ms: r.get(10)?,
            updated_at_ms: r.get(11)?,
        })
    }

    fn decode(self) -> Result<McpTxRow, StoreError> {
        let state = McpTxState::parse(&self.state).ok_or_else(|| {
            StoreError::Backend(format!(
                "mcp tx {} has unknown state `{}`",
                self.engine_tx_id, self.state
            ))
        })?;
        Ok(McpTxRow {
            engine_tx_id: from_sql_int(self.engine_tx_id)?,
            agent_id: self.agent_id,
            session_id: self.session_id,
            ref_name: self.ref_name,
            base_snapshot_id: self.base_snapshot_id,
            durable_tx_id: self.durable_tx_id,
            lease_ms: from_sql_int(self.lease_ms)?,
            state,
            staged_tx: self.staged_tx,
            staged_version: from_sql_int(self.staged_version)?,
            created_at_ms: from_sql_int(self.created_at_ms)?,
            updated_at_ms: from_sql_int(self.updated_at_ms)?,
        })
    }
}

fn select_mcp_tx(conn: &Connection, engine_tx_id: u64) -> Result<Option<McpTxRow>, StoreError> {
    conn.query_row(
        &format!("SELECT {MCP_TX_COLUMNS} FROM mcp_txs WHERE engine_tx_id = ?1"),
        params![to_sql_int(engine_tx_id)?],
        RawMcpTx::from_row,
    )
    .optional()
    .map_err(backend)?
    .map(RawMcpTx::decode)
    .transpose()
}

/// Crash-durable MCP transaction ids, `(agent, session)` bindings and staged state (Model 20,
/// `models/durable_tx_restart.qnt`; `proofs/SACE/DurableTxRestart.lean`).
///
/// `mcp_tx_seq` holds the ONE monotonic counter: [`Self::allocate_mcp_tx_id`] bumps it in an
/// IMMEDIATE transaction before an id is handed out, so no id is ever issued twice, across any
/// number of crashes (`invNoTxIdReuse`). `mcp_txs` rows are tombstoned (`state`), never deleted
/// while live, so a closed or expired id keeps answering as such after a restart.
impl SqliteStore {
    /// Allocate the next MCP `tx_id` (starting at 1) from the durable counter. The counter is
    /// committed before this returns; an id whose `begin_tx` then fails is simply never used.
    pub fn allocate_mcp_tx_id(&self) -> Result<u64, StoreError> {
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(backend)?;
        let stored: i64 = tx
            .query_row("SELECT next_tx_id FROM mcp_tx_seq WHERE id = 1", [], |r| {
                r.get(0)
            })
            .map_err(backend)?;
        // Defensive floor: never below an id some row already carries.
        let max_row: Option<i64> = tx
            .query_row("SELECT MAX(engine_tx_id) FROM mcp_txs", [], |r| r.get(0))
            .map_err(backend)?;
        let floor = max_row.map_or(1, |m| m.saturating_add(1));
        let id = from_sql_int(stored.max(floor).max(1))?;
        let next = id
            .checked_add(1)
            .ok_or_else(|| StoreError::Backend("MCP tx id sequence exhausted".into()))?;
        tx.execute(
            "UPDATE mcp_tx_seq SET next_tx_id = ?1 WHERE id = 1",
            params![to_sql_int(next)?],
        )
        .map_err(backend)?;
        tx.commit().map_err(backend)?;
        Ok(id)
    }

    /// The id [`Self::allocate_mcp_tx_id`] would hand out next (read-only).
    pub fn peek_next_mcp_tx_id(&self) -> Result<u64, StoreError> {
        let stored: i64 = self
            .conn()
            .query_row("SELECT next_tx_id FROM mcp_tx_seq WHERE id = 1", [], |r| {
                r.get(0)
            })
            .map_err(backend)?;
        from_sql_int(stored)
    }

    /// Insert the binding row of a freshly issued id. `false` (nothing changed) when the id
    /// already has a row: an id is bound to exactly one `(agent, session)` forever.
    pub fn insert_mcp_tx(&self, row: &McpTxRow) -> Result<bool, StoreError> {
        let inserted = self
            .conn()
            .execute(
                &format!(
                    "INSERT OR IGNORE INTO mcp_txs({MCP_TX_COLUMNS}) \
                     VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12)"
                ),
                params![
                    to_sql_int(row.engine_tx_id)?,
                    row.agent_id,
                    row.session_id,
                    row.ref_name,
                    row.base_snapshot_id,
                    row.durable_tx_id,
                    to_sql_int(row.lease_ms)?,
                    row.state.as_str(),
                    row.staged_tx,
                    to_sql_int(row.staged_version)?,
                    to_sql_int(row.created_at_ms)?,
                    to_sql_int(row.updated_at_ms)?,
                ],
            )
            .map_err(backend)?;
        Ok(inserted == 1)
    }

    /// The binding row of `engine_tx_id` (any state).
    pub fn get_mcp_tx(&self, engine_tx_id: u64) -> Result<Option<McpTxRow>, StoreError> {
        select_mcp_tx(&self.conn(), engine_tx_id)
    }

    /// Replace the staged tx (and its base) of an OPEN row and bump `staged_version`. `false`
    /// when the row is missing or no longer open (nothing is written then).
    pub fn save_mcp_tx_staged(
        &self,
        engine_tx_id: u64,
        base_snapshot_id: &str,
        staged_tx: &[u8],
        now_ms: u64,
    ) -> Result<bool, StoreError> {
        let changed = self
            .conn()
            .execute(
                "UPDATE mcp_txs SET staged_tx = ?1, base_snapshot_id = ?2, \
                 staged_version = staged_version + 1, updated_at_ms = ?3 \
                 WHERE engine_tx_id = ?4 AND state = 'open'",
                params![
                    staged_tx,
                    base_snapshot_id,
                    to_sql_int(now_ms)?,
                    to_sql_int(engine_tx_id)?
                ],
            )
            .map_err(backend)?;
        Ok(changed == 1)
    }

    /// `Open` -> `Committing` before a commit runs. `false` unless the row was open.
    pub fn mark_mcp_tx_committing(
        &self,
        engine_tx_id: u64,
        now_ms: u64,
    ) -> Result<bool, StoreError> {
        self.move_mcp_tx(engine_tx_id, "open", McpTxState::Committing, now_ms)
    }

    /// `Committing` -> `Open` after a commit was refused (the tx stays open for a retry).
    pub fn reopen_mcp_tx(&self, engine_tx_id: u64, now_ms: u64) -> Result<bool, StoreError> {
        self.move_mcp_tx(engine_tx_id, "committing", McpTxState::Open, now_ms)
    }

    fn move_mcp_tx(
        &self,
        engine_tx_id: u64,
        from: &str,
        to: McpTxState,
        now_ms: u64,
    ) -> Result<bool, StoreError> {
        let changed = self
            .conn()
            .execute(
                "UPDATE mcp_txs SET state = ?1, updated_at_ms = ?2 \
                 WHERE engine_tx_id = ?3 AND state = ?4",
                params![
                    to.as_str(),
                    to_sql_int(now_ms)?,
                    to_sql_int(engine_tx_id)?,
                    from
                ],
            )
            .map_err(backend)?;
        Ok(changed == 1)
    }

    /// Close an `Open` or `Committing` row (`Committed` / `Aborted` / `Expired`). Terminal
    /// states are final: returns `false` (nothing changed) for a missing or closed row.
    pub fn close_mcp_tx(
        &self,
        engine_tx_id: u64,
        state: McpTxState,
        now_ms: u64,
    ) -> Result<bool, StoreError> {
        if matches!(state, McpTxState::Open | McpTxState::Committing) {
            return Err(StoreError::Backend(
                "close_mcp_tx needs a terminal state".into(),
            ));
        }
        let mut conn = self.conn();
        let tx = conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(backend)?;
        let changed = tx
            .execute(
                "UPDATE mcp_txs SET state = ?1, updated_at_ms = ?2 \
                 WHERE engine_tx_id = ?3 AND state IN ('open', 'committing')",
                params![
                    state.as_str(),
                    to_sql_int(now_ms)?,
                    to_sql_int(engine_tx_id)?
                ],
            )
            .map_err(backend)?;
        // A closed tx can never commit again: its test gate goes in the same transaction.
        tx.execute(
            "DELETE FROM tx_test_gates WHERE tx_id = ?1",
            params![to_sql_int(engine_tx_id)?],
        )
        .map_err(backend)?;
        tx.commit().map_err(backend)?;
        Ok(changed == 1)
    }

    /// Every row in `state` (all rows when `None`), oldest id first.
    pub fn list_mcp_txs(&self, state: Option<McpTxState>) -> Result<Vec<McpTxRow>, StoreError> {
        let conn = self.conn();
        let mut stmt = conn
            .prepare(&format!(
                "SELECT {MCP_TX_COLUMNS} FROM mcp_txs \
                 WHERE ?1 IS NULL OR state = ?1 ORDER BY engine_tx_id"
            ))
            .map_err(backend)?;
        let raw = stmt
            .query_map(params![state.map(McpTxState::as_str)], RawMcpTx::from_row)
            .map_err(backend)?
            .collect::<rusqlite::Result<Vec<_>>>()
            .map_err(backend)?;
        raw.into_iter().map(RawMcpTx::decode).collect()
    }

    /// Delete tombstones (non-open rows) last updated before `older_than_ms`. The counter is
    /// untouched, so a pruned id is still never reissued. Returns the number removed.
    pub fn prune_closed_mcp_txs(&self, older_than_ms: u64) -> Result<usize, StoreError> {
        self.conn()
            .execute(
                "DELETE FROM mcp_txs WHERE state NOT IN ('open', 'committing') \
                 AND updated_at_ms < ?1",
                params![to_sql_int(older_than_ms)?],
            )
            .map_err(backend)
    }
}

#[cfg(test)]
mod mcp_tx_tests {
    use super::{McpTxRow, McpTxState};
    use crate::SqliteStore;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    /// Unique on-disk `SQLite` file (plus `-wal` / `-shm`), removed on drop.
    struct TempDb(PathBuf);

    impl TempDb {
        fn new(name: &str) -> Self {
            static SEQ: AtomicU64 = AtomicU64::new(0);
            let seq = SEQ.fetch_add(1, Ordering::Relaxed);
            Self(std::env::temp_dir().join(format!(
                "sace-mcp-tx-{name}-{}-{seq}.db",
                std::process::id()
            )))
        }

        fn open(&self) -> SqliteStore {
            SqliteStore::open(&self.0, 4).unwrap()
        }
    }

    impl Drop for TempDb {
        fn drop(&mut self) {
            for suffix in ["", "-wal", "-shm"] {
                let mut p = self.0.clone().into_os_string();
                p.push(suffix);
                let _ = std::fs::remove_file(PathBuf::from(p));
            }
        }
    }

    fn row(id: u64, session: &str) -> McpTxRow {
        McpTxRow {
            engine_tx_id: id,
            agent_id: "agent".into(),
            session_id: session.into(),
            ref_name: "main".into(),
            base_snapshot_id: "snap-0".into(),
            durable_tx_id: format!("tx_{id}"),
            lease_ms: 1_000,
            state: McpTxState::Open,
            staged_tx: b"{}".to_vec(),
            staged_version: 0,
            created_at_ms: 10,
            updated_at_ms: 10,
        }
    }

    #[test]
    fn tx_id_sequence_starts_at_one_and_never_resets_across_reopen() {
        let db = TempDb::new("seq");
        let mut issued = Vec::new();
        for _crash in 0..4 {
            // Every reopen is a "restart": the counter must keep climbing (`tx 25` incident).
            let store = db.open();
            assert_eq!(
                store.peek_next_mcp_tx_id().unwrap(),
                issued.len() as u64 + 1
            );
            for _ in 0..3 {
                issued.push(store.allocate_mcp_tx_id().unwrap());
            }
        }
        let expected: Vec<u64> = (1..=12).collect();
        assert_eq!(issued, expected, "ids are 1, 2, 3, ... with no reuse");
    }

    #[test]
    fn allocation_never_falls_below_an_existing_row() {
        let db = TempDb::new("floor");
        let store = db.open();
        // A row written by an older build that never bumped the counter.
        assert!(store.insert_mcp_tx(&row(41, "s1")).unwrap());
        assert_eq!(store.allocate_mcp_tx_id().unwrap(), 42);
        assert_eq!(store.allocate_mcp_tx_id().unwrap(), 43);
    }

    #[test]
    fn binding_rows_survive_reopen_and_close_exactly_once() {
        let db = TempDb::new("rows");
        {
            let store = db.open();
            let id = store.allocate_mcp_tx_id().unwrap();
            assert!(store.insert_mcp_tx(&row(id, "s1")).unwrap());
            assert!(
                !store.insert_mcp_tx(&row(id, "s2")).unwrap(),
                "an id is bound to exactly one session"
            );
            assert!(
                store
                    .save_mcp_tx_staged(id, "snap-1", b"{\"staged\":1}", 20)
                    .unwrap()
            );
        }
        let store = db.open();
        let got = store.get_mcp_tx(1).unwrap().unwrap();
        assert_eq!(got.session_id, "s1");
        assert_eq!(got.base_snapshot_id, "snap-1");
        assert_eq!(got.staged_tx, b"{\"staged\":1}".to_vec());
        assert_eq!(got.staged_version, 1);
        assert_eq!(store.list_mcp_txs(Some(McpTxState::Open)).unwrap().len(), 1);

        assert!(store.close_mcp_tx(1, McpTxState::Committed, 30).unwrap());
        assert!(
            !store.close_mcp_tx(1, McpTxState::Expired, 31).unwrap(),
            "terminal states are final"
        );
        assert!(
            !store.save_mcp_tx_staged(1, "snap-2", b"late", 32).unwrap(),
            "a closed tx never takes staged writes"
        );
        assert!(store.close_mcp_tx(1, McpTxState::Open, 33).is_err());
        assert_eq!(
            store.get_mcp_tx(1).unwrap().unwrap().state,
            McpTxState::Committed
        );
        assert!(
            store
                .list_mcp_txs(Some(McpTxState::Open))
                .unwrap()
                .is_empty()
        );

        // Pruning drops the tombstone but never rewinds the counter.
        assert_eq!(store.prune_closed_mcp_txs(31).unwrap(), 1);
        assert!(store.get_mcp_tx(1).unwrap().is_none());
        assert_eq!(store.allocate_mcp_tx_id().unwrap(), 2);
    }
}
