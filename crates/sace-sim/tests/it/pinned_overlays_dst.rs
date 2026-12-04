//! DST for the pinned-base `SQLite` HEAD index lifecycle and overlay reuse (issue #284 item 3),
//! matching `models/pinned_indexes.qnt` and `proofs/SACE/PinnedIndexes.lean`.
//!
//! A snapshot a GC pin holds (an open engine tx's base, a durable lease's base) keeps ONE shared
//! HEAD index while its ref advances past it, so agent A's reads of its base stay indexed after
//! agent B commits. The committing tx's own pin is released inside the landing commit's `SQLite`
//! transaction: sequential single-agent commits leave no throwaway overlay, and a commit that
//! fails (lost CAS, mid-transaction error) rolls the release back with everything else. Every
//! pin removal (`unpin` / abort, `narrow_pin` / `rebase_tx`, `delete_active_tx`,
//! `reap_expired_txs`) reclaims the overlays only it kept alive.
//!
//! - `dst_pin_release_rolls_back_with_failed_commit`: the scripted scenario of the issue.
//! - `dst_pinned_overlays_random_walks`: seeded random interleavings of begin / stage / commit
//!   (incl. write conflicts) / abort / rebase / durable leases (insert, delete, reap) / branch
//!   create + guarded delete / `gc_sweep` / failing store commits. After EVERY step: the pins are
//!   exactly the open txs' and leases' bases, every overlay serves a ref HEAD or a pinned
//!   snapshot over a live materialized base, every ref HEAD and pinned snapshot is indexed, and
//!   every read of each of them equals its ground-truth snapshot.

use rusqlite::{Connection, OpenFlags};
use sace_engine::{CommitEngine, CommitPins, DeltaCommit, ObjectStore, StoreError, TxId};
use sace_model::{Commit, Container, Snapshot, SymbolVersion};
use sace_sim::{MockAdapter, MockBody, make_symbol};
use sace_store_sqlite::SqliteStore;
use sace_store_sqlite::durable_tx::ActiveTxRow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

const MAIN: &str = "main";
const SYMS: usize = 8;
const CTR: &str = "m0";

/// How [`World::store_commit`] ends.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StoreCommit {
    Land,
    LostCas,
    MidTxError,
}

/// Ground truth of one snapshot: symbol id -> body.
type Content = BTreeMap<String, String>;

/// A file-backed store (so the test can inspect the index tables read-only), removed on drop.
struct TempDb(PathBuf);

impl TempDb {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "sace-pinned-overlays-{}-{tag}.db",
            std::process::id()
        ));
        let db = TempDb(path);
        db.remove();
        db
    }

    fn remove(&self) {
        for ext in ["", "-wal", "-shm"] {
            let mut p = self.0.clone().into_os_string();
            p.push(ext);
            let _ = std::fs::remove_file(PathBuf::from(p));
        }
    }
}

impl Drop for TempDb {
    fn drop(&mut self) {
        self.remove();
    }
}

fn root_snapshot() -> Snapshot {
    let mut syms = BTreeMap::new();
    let mut ctrs = BTreeMap::new();
    ctrs.insert(
        CTR.to_string(),
        Container::new(CTR, "mock", "module", "m0.mock", false),
    );
    for i in 0..SYMS {
        let id = format!("s{i}");
        syms.insert(
            id.clone(),
            make_symbol(
                &id,
                &id,
                "val",
                CTR,
                "1.0",
                &MockBody::default(),
                u64::try_from(i).unwrap() + 1,
                None,
            ),
        );
    }
    Snapshot::from_maps(syms, ctrs)
}

/// One store, one engine, the ground truth of every snapshot created, and the open txs' staged
/// bodies.
struct World {
    store: SqliteStore,
    db: TempDb,
    engine: CommitEngine,
    adapter: MockAdapter,
    truth: BTreeMap<String, Content>,
    staged: BTreeMap<TxId, Content>,
    /// Durable lease id -> its pinned base.
    leases: BTreeMap<String, (String, u64)>,
}

impl World {
    fn new(tag: &str) -> Self {
        let db = TempDb::new(tag);
        let mut store = SqliteStore::open(&db.0, 0).unwrap();
        let root = root_snapshot();
        let content: Content = root
            .symbols
            .iter()
            .map(|(id, sv)| (id.clone(), sv.body.clone()))
            .collect();
        let sid = root.snapshot_id.clone();
        store.ensure_root(root, MAIN).unwrap();
        // Test instrumentation: count every overlay ever CREATED (a throwaway overlay is created
        // and pruned within one commit + unpin, so the live count alone cannot see it).
        Connection::open(&db.0)
            .unwrap()
            .execute_batch(
                "CREATE TABLE dst_overlay_births(ov_key TEXT NOT NULL);
                 CREATE TRIGGER dst_overlay_birth AFTER INSERT ON head_overlays
                 BEGIN INSERT INTO dst_overlay_births VALUES (NEW.ov_key); END;",
            )
            .unwrap();
        World {
            store,
            db,
            engine: CommitEngine::new(1),
            adapter: MockAdapter::sound(),
            truth: BTreeMap::from([(sid, content)]),
            staged: BTreeMap::new(),
            leases: BTreeMap::new(),
        }
    }

    fn conn(&self) -> Connection {
        Connection::open_with_flags(&self.db.0, OpenFlags::SQLITE_OPEN_READ_ONLY).unwrap()
    }

    fn head(&self, r: &str) -> String {
        let cid = self.store.get_ref(r).unwrap();
        self.store.get_commit(&cid).unwrap().snapshot_id
    }

    fn begin(&mut self, r: &str) -> TxId {
        let tx = self.engine.begin_tx(&mut self.store, "dst", r).unwrap();
        self.staged.insert(tx, Content::new());
        tx
    }

    fn base(&self, tx: TxId) -> String {
        self.engine.active_tx(tx).unwrap().base_snapshot_id.clone()
    }

    fn stage(&mut self, tx: TxId, sym: &str, body: &str) {
        let base = self.base(tx);
        let mut sv: SymbolVersion = self
            .store
            .get_symbol_in_snapshot(&base, sym)
            .unwrap()
            .unwrap();
        sv.body = body.to_string();
        self.engine
            .stage_write(&self.store, &self.adapter, tx, sv, BTreeSet::new())
            .unwrap();
        self.staged
            .get_mut(&tx)
            .unwrap()
            .insert(sym.to_string(), body.to_string());
    }

    /// Commit `tx` through the engine; on success record the new snapshot's ground truth (the
    /// head it landed on plus the tx's writes). On failure the tx and its pin must survive.
    fn commit(&mut self, tx: TxId, ctx: &str) -> Option<Commit> {
        let target = self.engine.active_tx(tx).unwrap().target_ref.clone();
        let parent = self.head(&target);
        let pin = self.engine.tx_pin_key(tx);
        let base = self.base(tx);
        match self.engine.commit(&mut self.store, &self.adapter, tx) {
            Ok(commit) => {
                let mut content = self.truth[&parent].clone();
                content.extend(self.staged.remove(&tx).unwrap());
                self.truth.insert(commit.snapshot_id.clone(), content);
                assert!(
                    pins_of(&self.conn(), &pin).is_empty(),
                    "{ctx}: landed tx {tx} still pinned"
                );
                Some(commit)
            }
            Err(e) => {
                assert!(
                    self.engine.active_tx(tx).is_some(),
                    "{ctx}: refused tx {tx} closed ({e})"
                );
                assert_eq!(
                    pins_of(&self.conn(), &pin),
                    [base],
                    "{ctx}: refused tx {tx} lost its pin ({e})"
                );
                None
            }
        }
    }

    fn abort(&mut self, tx: TxId) {
        self.engine.abort(&mut self.store, tx).unwrap();
        self.staged.remove(&tx);
    }

    /// A store commit of `s0` on `tx`'s target ref that releases `tx`'s pin. `Land` must land
    /// with the pin gone in the same step; `LostCas` (stale expected parent) and `MidTxError` (a
    /// container both written and deleted, refused AFTER the release ran) must fail with
    /// everything, the release included, rolled back.
    fn store_commit(&mut self, tx: TxId, mode: StoreCommit, ctx: &str) {
        let target = self.engine.active_tx(tx).unwrap().target_ref.clone();
        let head_cid = self.store.get_ref(&target).unwrap();
        let parent = self.head(&target);
        let pin = self.engine.tx_pin_key(tx);
        let before = pins_of(&self.conn(), &pin);
        let body = format!("edit_store_{ctx}");
        let mut sv = self
            .store
            .get_symbol_in_snapshot(&parent, "s0")
            .unwrap()
            .unwrap();
        sv.body.clone_from(&body);
        sv.rehash();
        let syms = BTreeMap::from([("s0".to_string(), sv)]);
        let mut ctrs = BTreeMap::new();
        let mut deleted = BTreeSet::new();
        if mode == StoreCommit::MidTxError {
            let ctr = self
                .store
                .get_containers_in_snapshot(&parent, &BTreeSet::from([CTR.to_string()]))
                .unwrap()
                .remove(CTR)
                .unwrap();
            ctrs.insert(CTR.to_string(), ctr);
            deleted.insert(CTR.to_string());
        }
        let new_sid = format!("store-{ctx}");
        let commit = Commit::new(
            vec![head_cid.clone()],
            new_sid.clone(),
            "dst",
            self.store.get_commit(&head_cid).unwrap().seq + 1,
            BTreeSet::from(["s0".to_string()]),
        );
        let expected = if mode == StoreCommit::LostCas {
            "not-the-head"
        } else {
            &head_cid
        };
        let own = [pin.clone()];
        let landed = self.store.commit_delta_full(DeltaCommit {
            ref_name: &target,
            expected_parent_commit: expected,
            parent_snapshot_id: &parent,
            new_snapshot_id: &new_sid,
            commit: &commit,
            delta_symbols: &syms,
            delta_containers: &ctrs,
            deleted_containers: &deleted,
            pins: CommitPins::releasing(&own),
        });
        match (mode, landed) {
            (StoreCommit::Land, Ok(cid)) => {
                assert!(
                    pins_of(&self.conn(), &pin).is_empty(),
                    "{ctx}: landed without releasing its own pin"
                );
                assert_eq!(self.store.get_ref(&target).unwrap(), cid, "{ctx}");
                let mut content = self.truth[&parent].clone();
                content.insert("s0".into(), body);
                self.truth.insert(new_sid, content);
            }
            (StoreCommit::Land, Err(e)) => panic!("{ctx}: {e:?}"),
            (_, Ok(_)) => panic!("{ctx}: a failing commit landed"),
            (mode, Err(err)) => {
                assert_eq!(
                    matches!(err, StoreError::CasFailed { .. }),
                    mode == StoreCommit::LostCas,
                    "{ctx}: {err:?}"
                );
                assert_eq!(
                    pins_of(&self.conn(), &pin),
                    before,
                    "{ctx}: pin release leaked"
                );
                assert_eq!(self.store.get_ref(&target).unwrap(), head_cid, "{ctx}");
                assert!(!self.store.has_snapshot(&new_sid), "{ctx}");
            }
        }
    }

    fn lease(&mut self, id: &str, r: &str, expires: u64) {
        let base = self.head(r);
        let row = ActiveTxRow {
            tx_id: id.to_string(),
            agent_id: "dst".into(),
            base_snapshot_id: base.clone(),
            tx_version: 1,
            staged_json: b"[]".to_vec(),
            lease_expires_at_ms: expires,
            created_at_ms: 0,
            updated_at_ms: 0,
        };
        assert!(self.store.insert_active_tx(&row).unwrap());
        self.leases.insert(id.to_string(), (base, expires));
    }

    /// Ref HEADs and pinned snapshots: every one must be indexed and read exactly.
    fn live(&self) -> (BTreeSet<String>, BTreeSet<String>) {
        let heads = self
            .store
            .list_refs()
            .values()
            .map(|c| self.store.get_commit(c).unwrap().snapshot_id)
            .collect();
        let pinned = self
            .engine_pins()
            .into_values()
            .chain(self.leases.values().map(|(b, _)| b.clone()))
            .collect();
        (heads, pinned)
    }

    fn engine_pins(&self) -> BTreeMap<String, String> {
        self.staged
            .keys()
            .map(|tx| (self.engine.tx_pin_key(*tx), self.base(*tx)))
            .collect()
    }

    fn overlays(&self) -> usize {
        self.store.stats().head_overlays
    }

    /// Overlays created so far (see the trigger in [`Self::new`]).
    fn births(&self) -> usize {
        let n: i64 = self
            .conn()
            .query_row("SELECT COUNT(*) FROM dst_overlay_births", [], |r| r.get(0))
            .unwrap();
        usize::try_from(n).unwrap()
    }

    /// The invariants of `models/pinned_indexes.qnt` (`invAll`), checked on the real tables.
    fn check(&self, ctx: &str) -> usize {
        let conn = self.conn();
        // Pins are exactly the open txs' and leases' bases (`failedCommitKeepsPin`).
        let mut want: BTreeSet<(String, String)> = self.engine_pins().into_iter().collect();
        want.extend(
            self.leases
                .iter()
                .map(|(id, (base, _))| (id.clone(), base.clone())),
        );
        let got: BTreeSet<(String, String)> =
            rows(&conn, "SELECT pin_id, snapshot_id FROM gc_pins")
                .into_iter()
                .collect();
        assert_eq!(got, want, "{ctx}: gc_pins");

        let (heads, pinned) = self.live();
        let synced = rows(&conn, "SELECT ref_name, snapshot_id FROM head_refs_synced");
        let overlays: Vec<(String, String, String)> = conn
            .prepare("SELECT ov_key, base_key, snapshot_id FROM head_overlays")
            .unwrap()
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)))
            .unwrap()
            .collect::<Result<_, _>>()
            .unwrap();
        let keys: BTreeSet<&String> = synced.iter().map(|(k, _)| k).collect();
        let bases: BTreeSet<&String> = overlays.iter().map(|(_, b, _)| b).collect();
        for (ov, base, sid) in &overlays {
            // `overlayBaseLive`, `noOrphanOverlay`.
            assert!(
                keys.contains(base),
                "{ctx}: overlay {ov} over dead base {base}"
            );
            assert!(
                heads.contains(sid) || pinned.contains(sid),
                "{ctx}: orphan overlay {ov} at {sid}"
            );
        }
        for (key, sid) in &synced {
            assert!(
                heads.contains(sid) || pinned.contains(sid) || bases.contains(key),
                "{ctx}: orphan materialized index {key} at {sid}"
            );
        }
        let mut pinned_hits = 0;
        for sid in heads.union(&pinned) {
            let n = synced.iter().filter(|(_, s)| s == sid).count()
                + overlays.iter().filter(|(_, _, s)| s == sid).count();
            // `pinnedIndexed`: exactly one index per live snapshot, a pinned base included.
            assert_eq!(n, 1, "{ctx}: {sid} has {n} indexes");
            assert!(self.store.has_head_index(sid).unwrap(), "{ctx}: {sid}");
            if !heads.contains(sid) {
                pinned_hits += 1;
            }
            // `readsExact`.
            self.assert_reads(sid, ctx);
        }
        pinned_hits
    }

    fn assert_reads(&self, sid: &str, ctx: &str) {
        let truth = &self.truth[sid];
        for (id, body) in truth {
            let got = self
                .store
                .get_symbol_in_snapshot(sid, id)
                .unwrap()
                .map(|s| s.body);
            assert_eq!(got.as_deref(), Some(body.as_str()), "{ctx}: {sid} {id}");
        }
        let grep: BTreeSet<String> = self
            .store
            .grep_in_snapshot(sid, "edit_", 1_000)
            .unwrap()
            .into_iter()
            .map(|s| s.symbol_id)
            .collect();
        let want: BTreeSet<String> = truth
            .iter()
            .filter(|(_, b)| b.contains("edit_"))
            .map(|(id, _)| id.clone())
            .collect();
        assert_eq!(grep, want, "{ctx}: grep at {sid}");
        let members: BTreeSet<String> = self
            .store
            .container_members_in_snapshot(sid, CTR)
            .unwrap()
            .into_iter()
            .map(|s| s.symbol_id)
            .collect();
        assert_eq!(
            members,
            truth.keys().cloned().collect::<BTreeSet<_>>(),
            "{ctx}: members at {sid}"
        );
    }
}

fn rows(conn: &Connection, sql: &str) -> Vec<(String, String)> {
    conn.prepare(sql)
        .unwrap()
        .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))
        .unwrap()
        .collect::<Result<_, _>>()
        .unwrap()
}

fn pins_of(conn: &Connection, pin: &str) -> Vec<String> {
    conn.prepare("SELECT snapshot_id FROM gc_pins WHERE pin_id = ?1 ORDER BY snapshot_id")
        .unwrap()
        .query_map([pin], |r| r.get(0))
        .unwrap()
        .collect::<Result<_, _>>()
        .unwrap()
}

#[test]
fn dst_pin_release_rolls_back_with_failed_commit() {
    let mut w = World::new("scripted");
    let s0 = w.head(MAIN);

    // Sequential single-agent commits: each releases its own pin atomically -> 0 overlays.
    for i in 0..5 {
        let tx = w.begin(MAIN);
        w.stage(tx, &format!("s{i}"), &format!("edit_solo_{i}"));
        w.commit(tx, "solo").unwrap();
        assert_eq!(w.births(), 0, "solo commit {i} created a throwaway overlay");
        assert_eq!(w.overlays(), 0);
        assert_eq!(w.store.stats().active_pins, 0);
        w.check(&format!("solo {i}"));
    }
    assert!(
        !w.store.has_head_index(&s0).unwrap(),
        "unpinned S0 is not kept"
    );

    // Agents A and A2 pin S0; agent B commits S0 -> S1 -> S2 on main.
    let s0 = w.head(MAIN);
    let agent_a = w.begin(MAIN);
    let agent_a2 = w.begin(MAIN);
    for i in 0..2 {
        let agent_b = w.begin(MAIN);
        w.stage(agent_b, "s5", &format!("edit_b_{i}"));
        w.commit(agent_b, "agent B").unwrap();
        assert_eq!(w.overlays(), 1, "A and A2 share ONE overlay of S0");
        assert_eq!(
            w.births(),
            1,
            "S0's overlay is built once, never copied per commit"
        );
        assert!(w.store.has_head_index(&s0).unwrap(), "S0 keeps an index");
        assert_eq!(w.check("agent B"), 1);
    }

    // A's commit conflicts with B (same symbol): refused, pin and S0's overlay intact.
    w.stage(agent_a, "s5", "edit_a_conflict");
    assert!(w.commit(agent_a, "conflict").is_none());
    assert_eq!(w.overlays(), 1);
    w.check("conflict");

    // A store commit that releases A's pin, then fails: lost CAS and a mid-transaction error.
    w.store_commit(agent_a, StoreCommit::LostCas, "cas");
    w.store_commit(agent_a, StoreCommit::MidTxError, "mid-tx");
    assert_eq!(w.overlays(), 1);
    assert!(w.store.has_head_index(&s0).unwrap());
    w.check("failed store commits");

    // unpin (abort): A2 goes, A still pins S0, and S0's overlay stays.
    w.abort(agent_a2);
    assert_eq!(w.overlays(), 1, "A still pins S0");
    w.check("A2 aborted");
    // A's store commit lands: its own pin goes in the same step, and with it S0's overlay.
    w.store_commit(agent_a, StoreCommit::Land, "land");
    assert_eq!(
        w.overlays(),
        0,
        "last pin of S0 gone with the landing commit"
    );
    w.staged.remove(&agent_a);
    w.engine.abort(&mut w.store, agent_a).unwrap();
    w.check("A landed");

    // narrow_pin via rebase_tx.
    let old_base = w.head(MAIN);
    let rebaser = w.begin(MAIN);
    let agent_b = w.begin(MAIN);
    w.stage(agent_b, "s6", "edit_b_rebase");
    w.commit(agent_b, "rebase B").unwrap();
    assert_eq!(w.overlays(), 1);
    w.engine
        .rebase_tx(&mut w.store, &w.adapter, rebaser)
        .unwrap();
    assert_ne!(w.base(rebaser), old_base);
    assert_eq!(
        w.overlays(),
        0,
        "narrow_pin reclaimed the old base's overlay"
    );
    w.check("rebased");
    w.abort(rebaser);

    // Durable leases: delete_active_tx and reap_expired_txs reclaim immediately.
    for (i, reap) in [(0, false), (1, true)] {
        let id = format!("tx_lease_{i}");
        w.lease(&id, MAIN, 10);
        let agent_b = w.begin(MAIN);
        w.stage(agent_b, "s7", &format!("edit_lease_{i}"));
        w.commit(agent_b, "lease B").unwrap();
        assert_eq!(w.overlays(), 1, "the lease's base stays indexed");
        assert_eq!(w.check("leased"), 1);
        if reap {
            assert_eq!(w.store.reap_expired_txs(10).unwrap().len(), 1);
        } else {
            assert!(w.store.delete_active_tx(&id, None).unwrap().is_some());
        }
        w.leases.remove(&id);
        assert_eq!(w.overlays(), 0, "lease release reclaimed the overlay");
        w.check("lease released");
    }

    // A pinned base survives gc_sweep and still reads exactly.
    let agent_a = w.begin(MAIN);
    let agent_b = w.begin(MAIN);
    w.stage(agent_b, "s1", "edit_gc");
    w.commit(agent_b, "gc B").unwrap();
    w.store.gc_sweep();
    assert_eq!(w.check("gc"), 1);
    w.abort(agent_a);
    w.store.gc_sweep();
    assert_eq!(w.overlays(), 0);
    w.check("gc unpinned");
}

#[test]
fn dst_pinned_overlays_random_walks() {
    let mut pinned_hits = 0usize;
    let mut refused = 0usize;
    for seed in 1..=24u64 {
        let mut w = World::new(&format!("walk-{seed}"));
        let mut rng = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut pick = |n: usize| -> usize {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            usize::try_from(rng % u64::try_from(n).unwrap()).unwrap()
        };
        let mut now = 0u64;
        let mut branches = 0usize;
        for step in 0..70usize {
            let ctx = format!("seed {seed} step {step}");
            now += 1;
            let refs: Vec<String> = w.store.list_refs().into_keys().collect();
            let txs: Vec<TxId> = w.staged.keys().copied().collect();
            let any_tx = |p: usize| txs[p % txs.len().max(1)];
            match pick(16) {
                0 | 1 if txs.len() < 4 => {
                    w.begin(&refs[pick(refs.len())]);
                }
                2..=4 if !txs.is_empty() => {
                    let tx = any_tx(pick(8));
                    w.stage(
                        tx,
                        &format!("s{}", pick(SYMS)),
                        &format!("edit_{seed}_{step}"),
                    );
                }
                5 | 6 if !txs.is_empty() => {
                    let tx = any_tx(pick(8));
                    if w.staged[&tx].is_empty() {
                        w.stage(
                            tx,
                            &format!("s{}", pick(SYMS)),
                            &format!("edit_{seed}_{step}"),
                        );
                    }
                    if w.commit(tx, &ctx).is_none() {
                        refused += 1;
                    }
                }
                7 if !txs.is_empty() => w.abort(any_tx(pick(8))),
                8 if !txs.is_empty() => {
                    let tx = any_tx(pick(8));
                    let _ = w.engine.rebase_tx(&mut w.store, &w.adapter, tx);
                }
                9 if w.leases.len() < 3 => {
                    let id = format!("tx_{seed}_{step}");
                    let r = refs[pick(refs.len())].clone();
                    w.lease(&id, &r, now + 1 + u64::try_from(pick(12)).unwrap());
                }
                10 if !w.leases.is_empty() => {
                    if pick(2) == 0 {
                        let id = w.leases.keys().nth(pick(w.leases.len())).unwrap().clone();
                        assert!(w.store.delete_active_tx(&id, None).unwrap().is_some());
                        w.leases.remove(&id);
                    } else {
                        let reaped: BTreeSet<String> = w
                            .store
                            .reap_expired_txs(now)
                            .unwrap()
                            .into_iter()
                            .map(|e| e.tx_id)
                            .collect();
                        let due: BTreeSet<String> = w
                            .leases
                            .iter()
                            .filter(|(_, (_, exp))| *exp <= now)
                            .map(|(id, _)| id.clone())
                            .collect();
                        assert_eq!(reaped, due, "{ctx}: reap");
                        w.leases.retain(|id, _| !due.contains(id));
                    }
                }
                11 if refs.len() < 4 => {
                    let from = w.store.get_ref(&refs[pick(refs.len())]).unwrap();
                    branches += 1;
                    w.store
                        .cas_ref(&format!("b{branches}"), None, from)
                        .unwrap();
                }
                12 if refs.len() > 1 => {
                    let victim = refs[pick(refs.len())].clone();
                    let _ = w.engine.delete_ref(&mut w.store, &victim);
                }
                13 => {
                    w.store.gc_sweep();
                }
                14 if !txs.is_empty() => {
                    let mode = if pick(2) == 0 {
                        StoreCommit::LostCas
                    } else {
                        StoreCommit::MidTxError
                    };
                    w.store_commit(any_tx(pick(8)), mode, &ctx);
                }
                _ => {
                    // One-shot commit by agent B on a random ref.
                    let tx = w.begin(&refs[pick(refs.len())]);
                    w.stage(
                        tx,
                        &format!("s{}", pick(SYMS)),
                        &format!("edit_{seed}_{step}_b"),
                    );
                    if w.commit(tx, &ctx).is_none() {
                        w.abort(tx);
                    }
                }
            }
            pinned_hits += w.check(&ctx);
        }
        while let Some(tx) = w.staged.keys().next().copied() {
            w.abort(tx);
        }
        for id in w.leases.keys().cloned().collect::<Vec<_>>() {
            w.store.delete_active_tx(&id, None).unwrap();
        }
        w.leases.clear();
        w.check(&format!("seed {seed} drained"));
        assert_eq!(w.store.stats().active_pins, 0);
        let (heads, _) = w.live();
        assert!(
            w.overlays() <= heads.len(),
            "seed {seed}: pin-only overlays survived their pins"
        );
    }
    assert!(
        pinned_hits > 50,
        "pinned bases rarely indexed: {pinned_hits}"
    );
    assert!(refused > 0, "no refused commit exercised the kept pin");
}
