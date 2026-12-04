//! Fail-closed transactional test gate under a seeded DST (#241; Model 36
//! `models/test_gate.qnt`, `proofs/SACE/TestGate.lean`).
//!
//! Each trace drives the REAL durable pieces of the queued-`run_tests` gate: the repo DB's
//! `tx_test_gates` rows (`SqliteStore::{set,check,clear}_tx_test_gate`), the atomic gate clear in
//! `close_mcp_tx`, the orphan prune at repo open, real process restarts (the DB is dropped and
//! re-opened, in-memory test jobs are lost) and the commit-time `CommitPreconditions` check.
//! A seeded `SplitMix64` schedule interleaves begins, edits, rebases, queued tests and their
//! results, foreign commits that move the branch tip, restarts, commits and aborts. After every
//! step it checks:
//!
//! * `invGatedCommitIsTested`: a tx that queued a test only ever lands a (revision, snapshot)
//!   pair a passing test of it covered;
//! * `invClosedTxHasNoGate`: a committed / aborted tx holds no gate row;
//! * `invQueuedTxStaysGated`: an open tx that queued a test holds its gate, across restarts.

use sace_server::compiler_pool::{CommitPreconditions, PreconditionFailed};
use sace_sim::SplitMix64;
use sace_store_sqlite::durable_tx::{McpTxRow, McpTxState};
use sace_store_sqlite::{SqliteStore, TestGateCheck};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

const SEEDS: u64 = 24;
const STEPS: usize = 120;
const TXS: u64 = 3;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    Pending,
    Passed,
    Failed,
}

/// The in-memory queued job (lost on restart).
#[derive(Clone, Debug)]
struct Job {
    status: Status,
    rev: u64,
    base: String,
}

/// Client-side view of one tx (what the server's engine holds in memory and recovers).
#[derive(Clone, Debug, Default)]
struct Tx {
    open: bool,
    base: String,
    rev: u64,
    queued: bool,
    /// Ghost: (revision, snapshot) pairs a test of this tx passed on.
    passed: BTreeSet<(u64, String)>,
}

struct World {
    path: PathBuf,
    store: SqliteStore,
    tip: u64,
    next_engine_id: u64,
    /// Engine tx id currently bound to each logical tx slot.
    ids: BTreeMap<u64, u64>,
    txs: BTreeMap<u64, Tx>,
    jobs: BTreeMap<u64, Job>,
    /// Ghost log: (queued, tested) of every landed commit.
    landed: Vec<(bool, bool)>,
    restarts: usize,
    refusals: usize,
}

fn snap(tip: u64) -> String {
    format!("snap-{tip}")
}

impl World {
    fn new(seed: u64) -> Self {
        let path = std::env::temp_dir().join(format!(
            "sace-test-gate-dst-{seed}-{}.db",
            crate::unique_suffix()
        ));
        let store = SqliteStore::open(&path, 4).unwrap();
        Self {
            path,
            store,
            tip: 0,
            next_engine_id: 1,
            ids: BTreeMap::new(),
            txs: (0..TXS).map(|t| (t, Tx::default())).collect(),
            jobs: BTreeMap::new(),
            landed: Vec::new(),
            restarts: 0,
            refusals: 0,
        }
    }

    fn id(&self, t: u64) -> u64 {
        self.ids[&t]
    }

    fn begin(&mut self, t: u64) {
        if self.txs[&t].open {
            return;
        }
        let id = self.next_engine_id;
        self.next_engine_id += 1;
        self.store
            .insert_mcp_tx(&McpTxRow {
                engine_tx_id: id,
                agent_id: "agent".into(),
                session_id: "session".into(),
                ref_name: "main".into(),
                base_snapshot_id: snap(self.tip),
                durable_tx_id: format!("tx_{id}"),
                lease_ms: 60_000,
                state: McpTxState::Open,
                staged_tx: b"{}".to_vec(),
                staged_version: 0,
                created_at_ms: 1,
                updated_at_ms: 1,
            })
            .unwrap();
        // A fresh engine id never carries a gate (ids are never reused, Model 25).
        assert_eq!(self.store.get_tx_test_gate(id).unwrap(), None);
        self.ids.insert(t, id);
        self.txs.insert(
            t,
            Tx {
                open: true,
                base: snap(self.tip),
                ..Tx::default()
            },
        );
    }

    fn queue_test(&mut self, t: u64) {
        let tx = &self.txs[&t];
        if !tx.open {
            return;
        }
        // The gate row is written BEFORE the job is acknowledged.
        self.store.set_tx_test_gate(self.id(t), &tx.base).unwrap();
        let job = Job {
            status: Status::Pending,
            rev: tx.rev,
            base: tx.base.clone(),
        };
        self.jobs.insert(t, job);
        self.txs.get_mut(&t).unwrap().queued = true;
    }

    fn finish_test(&mut self, t: u64, ok: bool) {
        let Some(job) = self.jobs.get_mut(&t) else {
            return;
        };
        if job.status != Status::Pending {
            return;
        }
        job.status = if ok { Status::Passed } else { Status::Failed };
        if ok {
            let pair = (job.rev, job.base.clone());
            self.txs.get_mut(&t).unwrap().passed.insert(pair);
        }
    }

    /// A server restart: the in-memory jobs are gone, the DB is re-opened and recovery prunes
    /// gates of txs that can never commit again.
    fn restart(&mut self) {
        self.jobs.clear();
        let reopened = SqliteStore::open(&self.path, 4).unwrap();
        self.store = reopened;
        self.store.prune_orphan_tx_test_gates().unwrap();
        self.restarts += 1;
    }

    /// `Queue::commit_gate` + `CommitPreconditions` exactly as the server composes them.
    fn try_commit(&mut self, t: u64) {
        let tx = self.txs[&t].clone();
        if !tx.open {
            return;
        }
        let id = self.id(t);
        let gate = self.store.get_tx_test_gate(id).unwrap();
        let preconditions = match (self.jobs.get(&t), gate) {
            (None, None) => CommitPreconditions::default(),
            (None, Some(_)) => {
                // Restarted (or expired) with a gate: fail closed.
                self.refusals += 1;
                return;
            }
            (Some(job), gate) => {
                let ok = job.status == Status::Passed
                    && job.rev == tx.rev
                    && job.base == tx.base
                    && gate.as_deref() == Some(tx.base.as_str());
                if !ok {
                    self.refusals += 1;
                    return;
                }
                assert_eq!(
                    self.store.check_tx_test_gate(id, &tx.base).unwrap(),
                    TestGateCheck::Matches
                );
                CommitPreconditions {
                    required_tested_snapshot: gate,
                    ..CommitPreconditions::default()
                }
            }
        };
        // Phase 2, under the commit lock: the head this would land on.
        let landing = snap(self.tip);
        match preconditions.check(&format!("commit-{}", self.tip), &landing) {
            Ok(()) => {}
            Err(PreconditionFailed::TestedSnapshotMoved { head_snapshot, .. }) => {
                assert_eq!(head_snapshot, landing);
                self.refusals += 1;
                return;
            }
        }
        let tested = tx.passed.contains(&(tx.rev, landing));
        self.landed.push((tx.queued, tested));
        assert!(
            self.store
                .close_mcp_tx(id, McpTxState::Committed, 2)
                .unwrap()
        );
        self.jobs.remove(&t);
        self.txs.get_mut(&t).unwrap().open = false;
        self.tip += 1;
    }

    fn abort(&mut self, t: u64) {
        if !self.txs[&t].open {
            return;
        }
        assert!(
            self.store
                .close_mcp_tx(self.id(t), McpTxState::Aborted, 2)
                .unwrap()
        );
        self.jobs.remove(&t);
        self.txs.get_mut(&t).unwrap().open = false;
    }

    fn check(&self) {
        for (queued, tested) in &self.landed {
            assert!(!queued || *tested, "invGatedCommitIsTested");
        }
        for (t, tx) in &self.txs {
            let Some(&id) = self.ids.get(t) else {
                continue;
            };
            let gate = self.store.get_tx_test_gate(id).unwrap();
            if !tx.open {
                assert_eq!(gate, None, "invClosedTxHasNoGate (tx {id})");
            } else if tx.queued {
                assert!(gate.is_some(), "invQueuedTxStaysGated (tx {id})");
            }
        }
    }
}

impl Drop for World {
    fn drop(&mut self) {
        for suffix in ["", "-wal", "-shm"] {
            let mut path = self.path.clone().into_os_string();
            path.push(suffix);
            let _ = std::fs::remove_file(PathBuf::from(path));
        }
    }
}

#[test]
fn test_gate_dst_never_lands_an_untested_gated_commit() {
    let (mut gated_commits, mut restarts, mut refusals) = (0, 0, 0);
    for seed in 0..SEEDS {
        let mut rng = SplitMix64::new(0x7e57_6a7e ^ seed);
        let mut world = World::new(seed);
        for _ in 0..STEPS {
            let t = u64::try_from(rng.gen_range(usize::try_from(TXS).unwrap())).unwrap();
            match rng.gen_range(10) {
                0 => world.begin(t),
                1 => {
                    if world.txs[&t].open {
                        world.txs.get_mut(&t).unwrap().rev += 1;
                    }
                }
                2 => {
                    let tip = snap(world.tip);
                    if world.txs[&t].open {
                        world.txs.get_mut(&t).unwrap().base = tip;
                    }
                }
                3 => world.queue_test(t),
                4 | 5 => world.finish_test(t, rng.gen_range(4) != 0),
                6 => world.tip += 1,
                7 => world.restart(),
                8 => world.try_commit(t),
                _ => {
                    if rng.gen_range(3) == 0 {
                        world.abort(t);
                    } else {
                        world.begin(t);
                    }
                }
            }
            world.check();
        }
        gated_commits += world.landed.iter().filter(|(queued, _)| *queued).count();
        restarts += world.restarts;
        refusals += world.refusals;
    }
    // Non-vacuity: the schedule reached gated commits, restarts and fail-closed refusals.
    assert!(gated_commits > 0, "no gated commit landed");
    assert!(restarts > 0, "no restart happened");
    assert!(refusals > 0, "no commit was refused");
}

#[test]
fn a_restart_keeps_the_gate_and_only_recovery_of_dead_txs_prunes_it() {
    let mut world = World::new(u64::MAX);
    world.begin(0);
    world.begin(1);
    world.queue_test(0);
    world.queue_test(1);
    world.finish_test(0, true);
    // The branch moves after the pass: refused by the tested-snapshot precondition.
    world.tip += 1;
    world.try_commit(0);
    assert_eq!(world.refusals, 1);
    assert!(world.txs[&0].open);
    // Restart: the passing result is gone, the gate is not, so the commit fails closed.
    world.restart();
    world.check();
    world.txs.get_mut(&0).unwrap().base = snap(world.tip);
    world.try_commit(0);
    assert_eq!(world.refusals, 2);
    // Re-test on the new base, then the commit lands exactly what was tested.
    world.queue_test(0);
    world.finish_test(0, true);
    world.try_commit(0);
    assert_eq!(world.landed, vec![(true, true)]);
    world.check();
    // A tx row that died with its process loses its gate at the next recovery.
    let orphan = world.id(1);
    world
        .store
        .close_mcp_tx(orphan, McpTxState::Expired, 3)
        .unwrap();
    world.store.set_tx_test_gate(orphan, "stale").unwrap();
    world.restart();
    assert_eq!(world.store.get_tx_test_gate(orphan).unwrap(), None);
}
