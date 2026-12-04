//! Multi-repo registry mapping `repo_id` to its isolated `SQLite` WAL DB, read pool, compiler pool, and event bus.

use crate::adapter_pin::{self, AdapterPin};
use crate::compiler_pool::{CompilerPool, CompilerPoolConfig};
use crate::events::{BROADCAST_CAPACITY, EventBus, EventHub, RING_CAPACITY};
use crate::hot_swap::AdapterSlot;
use crate::promote::{
    self, AdapterSpec, PromotedContainer, PromotionError, PromotionJournal, PromotionPlan,
};
use crate::reload::{FileFingerprint, WatchState};
use crate::repo_layout::RepoLayout;
use crate::tx_store::DurableTxStore;
use sace_adapter_stdio::StdioAdapter;
use sace_engine::{Clock, LanguageAdapter, ObjectStore, RouterAdapter};
use sace_mcp::adapter_catalog::{self, Wiring};
use sace_mcp::repo_config::CONFIG_PATH;
use sace_model::{Commit, Contract, Snapshot};
use sace_store_sqlite::SqliteStore;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// Descriptor of one registered repository hosted by `sace-server`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RepoEntry {
    pub repo_id: String,
    /// Always `{data_dir}/{repo_id}.sace.db`; [`RepoRegistry::new_entry`] derives it.
    pub db_path: PathBuf,
    pub repo_root: Option<PathBuf>,
    /// Optional interval for pulling origin/main into the SACE graph.
    pub auto_sync_secs: Option<u64>,
    /// Language adapter sidecars as `(language, [program, args...])`. A pinned sidecar's command
    /// points into its pinned bundle (see [`crate::adapter_pin`]).
    pub adapters: Vec<(String, Vec<String>)>,
    /// Pinned bundles by language (issue #139); a stdio adapter without one runs from the path
    /// its command names (registered before pinning, or with `--no-pin`).
    pub pins: BTreeMap<String, AdapterPin>,
}

/// Multi-repo registry (one `SQLite` WAL DB per repo, lazy open, bounded LRU eviction).
pub struct RepoRegistry {
    config: RegistryConfig,
    clock: Arc<dyn Clock>,
    state: Mutex<RegistryState>,
    /// Per-repo event buses; one bus per registered repo, independent of handle lifetime. The
    /// SAME hub is shared with [`crate::AppState::events`], so every commit published by the
    /// HTTP layers reaches [`RepoHandle::events`] subscribers too.
    events: Arc<EventHub>,
    /// `false` for [`Self::new`]: metadata lives in memory only.
    persist_metadata: bool,
}

impl RepoRegistry {
    /// Create `data_dir` if needed and load `registry.json`, failing loudly on corrupt metadata.
    pub fn open(config: RegistryConfig, clock: Arc<dyn Clock>) -> Result<Self, RegistryError> {
        let events = Arc::new(EventHub::with_capacity(
            config.event_ring_capacity,
            config.event_broadcast_capacity,
        ));
        Self::open_with_events(config, clock, events)
    }

    /// [`Self::open`] publishing into an existing (shared) [`EventHub`].
    pub fn open_with_events(
        config: RegistryConfig,
        clock: Arc<dyn Clock>,
        events: Arc<EventHub>,
    ) -> Result<Self, RegistryError> {
        fs::create_dir_all(&config.data_dir).map_err(|source| RegistryError::Io {
            path: config.data_dir.clone(),
            source: Arc::new(source),
        })?;
        let registry_path = config.data_dir.join(REGISTRY_FILE);
        let fingerprint =
            FileFingerprint::of(&registry_path).map_err(|source| RegistryError::Io {
                path: registry_path.clone(),
                source: Arc::new(source),
            })?;
        let entries = load_entries(&config.data_dir)?;
        let mut watch = WatchState::default();
        watch.applied(fingerprint);
        let registry = Self {
            config,
            clock,
            events,
            persist_metadata: true,
            state: Mutex::new(RegistryState {
                entries,
                watch,
                ..RegistryState::default()
            }),
        };
        // Crash recovery: settle every promotion journal left by a crash between a promotion
        // commit and its `registry.json` update before serving anything.
        let ids: Vec<String> = registry.state().entries.keys().cloned().collect();
        for repo_id in ids {
            registry
                .recover_promotion(&repo_id)
                .map_err(|e| RegistryError::Metadata {
                    path: promote::journal_path(&registry.config.data_dir, &repo_id),
                    message: e.to_string(),
                })?;
        }
        Ok(registry)
    }

    /// Ephemeral registry for tests and scaffolding: metadata is never written, repo DBs live in a
    /// fresh `{temp_dir}/sace-registry-ephemeral-{pid}-{n}` created on first open. Production
    /// servers use [`Self::open`] / [`Self::open_at`].
    pub fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let data_dir = std::env::temp_dir().join(format!(
            "sace-registry-ephemeral-{}-{n}",
            std::process::id()
        ));
        let config = RegistryConfig::new(data_dir);
        let events = Arc::new(EventHub::with_capacity(
            config.event_ring_capacity,
            config.event_broadcast_capacity,
        ));
        Self {
            config,
            clock: Arc::new(sace_mcp::SystemClock),
            state: Mutex::new(RegistryState::default()),
            events,
            persist_metadata: false,
        }
    }

    /// [`Self::open`] at `data_dir` with default limits and the wall clock for commit timestamps.
    pub fn open_at(data_dir: impl Into<PathBuf>) -> Result<Self, RegistryError> {
        Self::open(
            RegistryConfig::new(data_dir),
            Arc::new(sace_mcp::SystemClock),
        )
    }

    fn state(&self) -> MutexGuard<'_, RegistryState> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    pub fn config(&self) -> &RegistryConfig {
        &self.config
    }

    /// The registry-wide event hub (shared with [`crate::AppState::events`]).
    pub fn event_hub(&self) -> &Arc<EventHub> {
        &self.events
    }

    /// The injected clock (commit timestamps, lease math, duration metrics).
    pub fn clock(&self) -> &Arc<dyn Clock> {
        &self.clock
    }

    pub fn registry_path(&self) -> PathBuf {
        self.config.data_dir.join(REGISTRY_FILE)
    }

    /// `{data_dir}/{repo_id}.sace.db` for a valid `repo_id`.
    pub fn db_path_for(&self, repo_id: &str) -> Result<PathBuf, RegistryError> {
        validate_repo_id(repo_id)?;
        Ok(db_path_in(&self.config.data_dir, repo_id))
    }

    /// Build a [`RepoEntry`] whose `db_path` is derived from `repo_id`.
    pub fn new_entry(
        &self,
        repo_id: &str,
        repo_root: Option<PathBuf>,
        adapters: Vec<(String, Vec<String>)>,
    ) -> Result<RepoEntry, RegistryError> {
        Ok(RepoEntry {
            repo_id: repo_id.to_string(),
            db_path: self.db_path_for(repo_id)?,
            repo_root,
            auto_sync_secs: None,
            adapters,
            pins: BTreeMap::new(),
        })
    }

    /// With [`RegistryConfig::pin_adapters`], copy every not-yet-pinned stdio adapter of
    /// `adapters` into `{data_dir}/adapters/` and point its command at the copy, recording the
    /// pin in `pins`. Builtins and `PATH` programs are left as they are.
    fn pin_specs(
        &self,
        adapters: &mut [AdapterSpec],
        pins: &mut BTreeMap<String, AdapterPin>,
    ) -> Result<(), RegistryError> {
        if !self.config.pin_adapters || !self.persist_metadata {
            return Ok(());
        }
        for (language, command) in adapters.iter_mut() {
            if pins.contains_key(language) {
                continue;
            }
            let pinned = adapter_pin::pin_command(&self.config.data_dir, language, command)
                .map_err(|e| RegistryError::Pin(format!("adapter `{language}`: {e}")))?;
            if let Some((argv, pin)) = pinned {
                *command = argv;
                pins.insert(language.clone(), pin);
            }
        }
        Ok(())
    }

    /// [`Self::pin_specs`] over an entry's own adapters and pins.
    fn pin_entry(&self, entry: &mut RepoEntry) -> Result<(), RegistryError> {
        let mut adapters = std::mem::take(&mut entry.adapters);
        let result = self.pin_specs(&mut adapters, &mut entry.pins);
        entry.adapters = adapters;
        result
    }

    /// Explicitly (re-)pin `repo_id`'s stdio adapters from their SOURCE commands (issue #139):
    /// the only step that changes which adapter build a repo runs once pinned. `languages`
    /// selects adapters (empty = all). An unpinned adapter is pinned for the first time; a
    /// pinned one whose source changed gets a new pin beside the old one (never deleted, so a
    /// process still running it is undisturbed). Persists `registry.json` when anything changed;
    /// a running `serve` hot-swaps the repo's sidecars on its next registry reload.
    pub fn repin_adapters(
        &self,
        repo_id: &str,
        languages: &[String],
    ) -> Result<Vec<RepinOutcome>, RegistryError> {
        validate_repo_id(repo_id)?;
        self.merge_disk_edits();
        let entry = self
            .get_entry(repo_id)
            .ok_or_else(|| RegistryError::NotFound(repo_id.to_string()))?;
        if let Some(unknown) = languages
            .iter()
            .find(|l| !entry.adapters.iter().any(|(lang, _)| lang == *l))
        {
            return Err(RegistryError::Pin(format!(
                "repo `{repo_id}` has no adapter for language `{unknown}`"
            )));
        }
        let mut adapters = entry.adapters.clone();
        let mut pins = entry.pins.clone();
        let mut outcomes = Vec::new();
        for (language, command) in &mut adapters {
            if !languages.is_empty() && !languages.contains(language) {
                continue;
            }
            let previous = pins.get(language.as_str()).cloned();
            let source = previous
                .as_ref()
                .map_or_else(|| command.clone(), |pin| pin.source_command.clone());
            let pinned = adapter_pin::pin_command(&self.config.data_dir, language, &source)
                .map_err(|e| RegistryError::Pin(format!("adapter `{language}`: {e}")))?;
            let Some((argv, pin)) = pinned else {
                if previous.is_some() {
                    return Err(RegistryError::Pin(format!(
                        "adapter `{language}`: its source command {source:?} no longer names a \
                         bundle to pin (moved or deleted); the current pin is kept"
                    )));
                }
                continue;
            };
            let changed = previous.as_ref().is_none_or(|p| p.hash != pin.hash);
            outcomes.push(RepinOutcome {
                language: language.clone(),
                previous_hash: previous.map(|p| p.hash),
                hash: pin.hash.clone(),
                bundle: pin.bundle.clone(),
                changed,
            });
            *command = argv;
            pins.insert(language.clone(), pin);
        }
        if outcomes.iter().any(|o| o.changed) {
            self.set_adapters(repo_id, adapters, pins)
                .map_err(|e| RegistryError::Pin(e.to_string()))?;
        }
        Ok(outcomes)
    }

    fn check_entry(&self, entry: &RepoEntry) -> Result<(), RegistryError> {
        let expected = self.db_path_for(&entry.repo_id)?;
        if entry.db_path == expected {
            Ok(())
        } else {
            Err(RegistryError::DbPathMismatch {
                repo_id: entry.repo_id.clone(),
                expected,
            })
        }
    }

    /// All registered repos, sorted by `repo_id`.
    pub fn list(&self) -> Vec<RepoEntry> {
        self.state().entries.values().cloned().collect()
    }

    pub fn get_entry(&self, repo_id: &str) -> Option<RepoEntry> {
        self.state().entries.get(repo_id).cloned()
    }

    /// Ids of the repos whose handles are currently open, sorted.
    pub fn open_repo_ids(&self) -> Vec<String> {
        self.state().open.keys().cloned().collect()
    }

    /// Every currently open handle WITHOUT refreshing its LRU stamp (for background work such
    /// as the lease reaper, which must not make idle repos look recently used). Holding the
    /// returned `Arc`s pins the handles; drop them promptly.
    pub fn open_repo_handles_snapshot(&self) -> Vec<Arc<RepoHandle>> {
        self.state()
            .open
            .values()
            .map(|open| Arc::clone(&open.handle))
            .collect()
    }

    /// Register `entry` and persist `registry.json`. The DB file is opened lazily. The live
    /// registry serves the repo as soon as this returns (no restart); out-of-process edits of
    /// `registry.json` are merged first so this write never drops them.
    pub fn register_repo(&self, mut entry: RepoEntry) -> Result<(), RegistryError> {
        self.check_entry(&entry)?;
        self.pin_entry(&mut entry)?;
        self.merge_disk_edits();
        let mut state = self.state();
        let repo_id = entry.repo_id.clone();
        if state.entries.contains_key(&repo_id) || state.importing.contains(&repo_id) {
            return Err(RegistryError::AlreadyRegistered(repo_id));
        }
        state.entries.insert(repo_id.clone(), entry);
        if let Err(e) = self.persist(&mut state) {
            state.entries.remove(&repo_id);
            return Err(e);
        }
        Ok(())
    }

    /// Unregister `repo_id` and persist. Refused with [`RegistryError::Busy`] while its handle is
    /// in use. The repo's DB file is kept on disk (re-register to serve it again).
    pub fn unregister_repo(&self, repo_id: &str) -> Result<RepoEntry, RegistryError> {
        validate_repo_id(repo_id)?;
        let (closed, removed) = {
            let mut state = self.state();
            if !state.entries.contains_key(repo_id) {
                return Err(RegistryError::NotFound(repo_id.to_string()));
            }
            if state.open.get(repo_id).is_some_and(|o| !o.is_idle()) {
                return Err(RegistryError::Busy(repo_id.to_string()));
            }
            let Some(entry) = state.entries.remove(repo_id) else {
                return Err(RegistryError::NotFound(repo_id.to_string()));
            };
            if let Err(e) = self.persist(&mut state) {
                state.entries.insert(repo_id.to_string(), entry);
                return Err(e);
            }
            (state.open.remove(repo_id), entry)
        };
        // Close the SQLite connection outside the registry lock; live subscribers end.
        drop(closed);
        self.events.remove(repo_id);
        Ok(removed)
    }

    /// Return the open handle for `repo_id`, opening its DB lazily. When `max_open_repos` handles
    /// are open, the least-recently-used idle one is evicted; with none idle, `Saturated`.
    ///
    /// A repo missing from the in-memory registry triggers one [`Self::reload_if_changed`] (a
    /// `stat` of `registry.json`), so a repo registered by `sace-server repo register` while the
    /// server runs is served on its first request.
    pub fn open_or_get(&self, repo_id: &str) -> Result<Arc<RepoHandle>, RegistryError> {
        match self.open_or_get_loaded(repo_id) {
            Err(RegistryError::NotFound(missing)) => match self.reload_if_changed() {
                Ok(Some(report)) if !report.added.is_empty() => self.open_or_get_loaded(repo_id),
                Ok(_) => Err(RegistryError::NotFound(missing)),
                Err(e) => {
                    eprintln!(
                        "sace-server: registry.json reload rejected, keeping the live registry: {e}"
                    );
                    Err(RegistryError::NotFound(missing))
                }
            },
            other => other,
        }
    }

    /// Why the newest on-disk `registry.json` version was rejected (`None` once one applies).
    pub fn last_reload_error(&self) -> Option<String> {
        self.state().watch.last_error.clone()
    }

    /// [`Self::open_or_get`] against the in-memory entries only.
    fn open_or_get_loaded(&self, repo_id: &str) -> Result<Arc<RepoHandle>, RegistryError> {
        let mut attempts = 0;
        loop {
            match self.open_or_get_once(repo_id) {
                Err(RegistryError::Stale(_)) if attempts < MAX_STALE_REOPENS => attempts += 1,
                other => return other,
            }
        }
    }

    /// One attempt of [`Self::open_or_get_loaded`].
    fn open_or_get_once(&self, repo_id: &str) -> Result<Arc<RepoHandle>, RegistryError> {
        validate_repo_id(repo_id)?;
        let (entry, pending) = {
            let mut state = self.state();
            let tick = state.next_tick();
            if let Some(open) = state.open.get_mut(repo_id) {
                open.last_used = tick;
                return Ok(Arc::clone(&open.handle));
            }
            if let Some(pending) = state.in_flight.get(repo_id).cloned() {
                drop(state);
                return pending.wait().clone();
            }
            let entry = state
                .entries
                .get(repo_id)
                .cloned()
                .ok_or_else(|| RegistryError::NotFound(repo_id.to_string()))?;
            let pending = Arc::new(PendingOpen::new());
            state
                .in_flight
                .insert(repo_id.to_string(), Arc::clone(&pending));
            (entry, pending)
        };
        let mut flight = OpenFlight {
            registry: self,
            repo_id,
            pending: &pending,
            outcome: None,
        };
        let result = self.open_registered(entry);
        flight.outcome = Some(result.clone());
        result
    }

    /// Open `SQLite` and start the adapter pool with the registry lock released.
    fn open_registered(&self, entry: RepoEntry) -> Result<Arc<RepoHandle>, RegistryError> {
        let store = open_store(&entry, self.config.store_cache_cap)?;
        let events = self.events.bus(&entry.repo_id);
        let fresh = Arc::new(RepoHandle::open(
            entry,
            store,
            events,
            &self.config,
            &self.clock,
        )?);
        let (result, discarded) = self.install(fresh);
        drop(discarded);
        result
    }

    /// Insert a freshly opened handle (or adopt one a racing caller installed first). Returns the
    /// handles to close outside the lock.
    fn install(
        &self,
        fresh: Arc<RepoHandle>,
    ) -> (Result<Arc<RepoHandle>, RegistryError>, Vec<Arc<RepoHandle>>) {
        let repo_id = fresh.repo_id().to_string();
        let mut state = self.state();
        let Some(expected) = state
            .entries
            .get(&repo_id)
            .map(|entry| effective_adapters(entry, &self.config).clone())
        else {
            return (Err(RegistryError::NotFound(repo_id)), vec![fresh]);
        };
        let tick = state.next_tick();
        if let Some(open) = state.open.get_mut(&repo_id) {
            open.last_used = tick;
            return (Ok(Arc::clone(&open.handle)), vec![fresh]);
        }
        // Opened from an entry whose adapter set changed meanwhile (live promotion / reload):
        // never install a handle routing to a stale adapter set.
        if fresh.adapter_specs() != expected {
            return (Err(RegistryError::Stale(repo_id)), vec![fresh]);
        }
        let mut discarded = Vec::new();
        let max_open = self.config.max_open_repos.max(1);
        while state.open.len() >= max_open {
            let victim = state
                .open
                .iter()
                .filter(|(_, o)| o.is_idle())
                .min_by_key(|(_, o)| o.last_used)
                .map(|(id, _)| id.clone());
            let Some(victim) = victim else {
                discarded.push(fresh);
                return (Err(RegistryError::Saturated { max_open }), discarded);
            };
            if let Some(evicted) = state.open.remove(&victim) {
                discarded.push(evicted.handle);
            }
        }
        state.open.insert(
            repo_id,
            OpenRepo {
                handle: Arc::clone(&fresh),
                last_used: tick,
            },
        );
        (Ok(fresh), discarded)
    }

    /// Register `repo_id` and import `repo_root` into its isolated DB with the configured
    /// `default_adapters`; the root `main` commit is authored by `agent_id`.
    pub fn import_repo(
        &self,
        repo_id: &str,
        repo_root: &Path,
        agent_id: &str,
    ) -> Result<ImportOutcome, RegistryError> {
        self.import_repo_with_adapters(
            repo_id,
            repo_root,
            agent_id,
            self.config.default_adapters.clone(),
        )
    }

    /// [`Self::import_repo`] with an explicit adapter config (persisted with the entry).
    pub fn import_repo_with_adapters(
        &self,
        repo_id: &str,
        repo_root: &Path,
        agent_id: &str,
        adapters: Vec<(String, Vec<String>)>,
    ) -> Result<ImportOutcome, RegistryError> {
        let entry = self.new_entry(repo_id, Some(repo_root.to_path_buf()), adapters)?;
        self.import_configured_repo(entry, repo_root, agent_id)
    }

    pub(crate) fn import_configured_repo(
        &self,
        mut entry: RepoEntry,
        repo_root: &Path,
        agent_id: &str,
    ) -> Result<ImportOutcome, RegistryError> {
        if entry.adapters.is_empty() {
            return Err(RegistryError::NoAdapters(entry.repo_id));
        }
        let _reservation = self.reserve_import(&entry.repo_id)?;
        // The import itself already runs the pinned build.
        self.pin_entry(&mut entry)?;
        // `sace.toml` (#142) shapes the import: read through the config adapter, validated first.
        let layout = RepoLayout::for_import(repo_root).map_err(RegistryError::Adapter)?;
        let target = layout
            .config()
            .map_or_else(sace_git::pr::GitTarget::default, |config| {
                config.git.export_target()
            });
        let (snapshot, git_sha) =
            sace_git::pr::with_import_baseline(repo_root, &target, |import_root, git_sha| {
                let layout = RepoLayout::for_import(import_root).map_err(RegistryError::Adapter)?;
                let adapter = spawn_adapters_with_env(
                    &entry.adapters,
                    Some(import_root),
                    false,
                    &[],
                    None,
                    None,
                    &layout,
                )?;
                let root = import_root.to_string_lossy();
                let snapshot = adapter.import_repo(&root).map_err(|error| {
                    RegistryError::Adapter(format!(
                        "failed to import `{}`: {error}",
                        import_root.display()
                    ))
                })?;
                check_imported_config(&layout, &snapshot)?;
                Ok::<_, RegistryError>((snapshot, git_sha.map(str::to_owned)))
            })
            .map_err(|error| RegistryError::Adapter(error.to_string()))??;
        self.finish_import(entry, agent_id, snapshot, git_sha.as_deref())
    }

    /// Register `entry` and write `snapshot` as the root `main` commit of its fresh DB. Refused if
    /// the repo is registered or its DB already has a `main` ref.
    pub fn import_snapshot(
        &self,
        mut entry: RepoEntry,
        agent_id: &str,
        snapshot: Snapshot,
    ) -> Result<ImportOutcome, RegistryError> {
        self.check_entry(&entry)?;
        let _reservation = self.reserve_import(&entry.repo_id)?;
        self.pin_entry(&mut entry)?;
        let git_sha = entry
            .repo_root
            .as_deref()
            .and_then(sace_git::clean_head_sha);
        self.finish_import(entry, agent_id, snapshot, git_sha.as_deref())
    }

    /// Reserve `repo_id` for an import so concurrent imports / registers of it are refused.
    fn reserve_import(&self, repo_id: &str) -> Result<ImportReservation<'_>, RegistryError> {
        let mut state = self.state();
        if state.entries.contains_key(repo_id) || !state.importing.insert(repo_id.to_string()) {
            return Err(RegistryError::AlreadyRegistered(repo_id.to_string()));
        }
        Ok(ImportReservation {
            registry: self,
            repo_id: repo_id.to_string(),
        })
    }

    fn finish_import(
        &self,
        entry: RepoEntry,
        agent_id: &str,
        snapshot: Snapshot,
        git_sha: Option<&str>,
    ) -> Result<ImportOutcome, RegistryError> {
        let store_err = |e: sace_engine::StoreError| RegistryError::Store {
            repo_id: entry.repo_id.clone(),
            message: e.to_string(),
        };
        let mut store = open_store(&entry, self.config.store_cache_cap)?;
        if store.get_ref("main").is_ok() {
            return Err(RegistryError::AlreadyImported(entry.repo_id.clone()));
        }
        let source = entry
            .repo_root
            .as_ref()
            .map_or_else(|| entry.repo_id.clone(), |p| p.display().to_string());
        let snapshot_id = store.put_snapshot(snapshot).map_err(store_err)?;
        let root = Commit::new(vec![], snapshot_id, agent_id, 0, BTreeSet::new()).with_meta(
            Some(format!("initial import of {source}")),
            Some(self.clock.now_ms()),
        );
        let commit_id = store.put_commit(root).map_err(store_err)?;
        store
            .cas_ref("main", None, commit_id.clone())
            .map_err(store_err)?;
        // Associate a clean Git import with its configured tracking ref and cursor.
        let layout = RepoLayout::at_ref(&store, "main", &entry.repo_id);
        let target = layout
            .config()
            .map_or_else(sace_git::pr::GitTarget::default, |config| {
                config.git.export_target()
            });
        if let Some(sha) = git_sha {
            store.record_git_sha(sha, &commit_id).map_err(store_err)?;
            // Seed the tracking ref unless `target.branch` exists and diverges from `sha`
            // (e.g. direct snapshot registration while HEAD is on a feature branch). When the
            // repo has no `target.branch` ref at all (such as a fresh `master`-only checkout),
            // `with_import_baseline` imported `sha` directly and the tracking ref seeds to it.
            let on_target = entry.repo_root.as_deref().is_some_and(|repo| {
                sace_git::pr::import_merge_base(repo, &target, sha).is_none_or(|base| base == sha)
            });
            if on_target {
                if store.get_ref(&target.tracking_ref).is_err() {
                    store
                        .cas_ref(&target.tracking_ref, None, commit_id.clone())
                        .map_err(store_err)?;
                }
                store
                    .record_git_ref_cursor(&target.tracking_ref, sha, &commit_id)
                    .map_err(store_err)?;
            }
        }
        drop(store);
        self.merge_disk_edits();
        let mut state = self.state();
        state.entries.insert(entry.repo_id.clone(), entry.clone());
        if let Err(e) = self.persist(&mut state) {
            state.entries.remove(&entry.repo_id);
            return Err(e);
        }
        Ok(ImportOutcome { entry, commit_id })
    }

    /// Apply out-of-process `registry.json` edits (e.g. `sace-server repo register` against this
    /// data dir) to the live registry before this process persists its own change, so a
    /// registration here never overwrites one made there. A rejected (corrupt) file keeps the
    /// live registry, exactly as on the repo-miss path of [`Self::open_or_get`].
    fn merge_disk_edits(&self) {
        if let Err(e) = self.reload_if_changed() {
            eprintln!("sace-server: registry.json reload rejected, keeping the live registry: {e}");
        }
    }

    /// Atomically rewrite `registry.json` (`0600` temp file, fsync, rename, fsync dir).
    fn persist(&self, state: &mut RegistryState) -> Result<(), RegistryError> {
        if !self.persist_metadata {
            return Ok(());
        }
        let path = self.registry_path();
        let file = RegistryFile {
            version: REGISTRY_FORMAT_VERSION,
            repos: state
                .entries
                .values()
                .map(|e| PersistedRepo {
                    repo_id: e.repo_id.clone(),
                    repo_root: e.repo_root.clone(),
                    auto_sync_secs: e.auto_sync_secs,
                    adapters: e.adapters.clone(),
                    pins: e.pins.clone(),
                })
                .collect(),
        };
        let bytes = serde_json::to_vec_pretty(&file).map_err(|e| RegistryError::Metadata {
            path: path.clone(),
            message: e.to_string(),
        })?;
        write_atomic(&path, &bytes)?;
        // Our own write is the live version: a reload must not treat it as an external edit.
        state
            .watch
            .applied(FileFingerprint::of(&path).ok().flatten());
        Ok(())
    }

    /// Re-read `registry.json` if its fingerprint changed (e.g. `sace-server repo register` ran
    /// against this data dir) and swap in the new repo set. `Ok(None)` = nothing changed (also
    /// for the ephemeral registry and a missing file). Corrupt metadata is an `Err` reported
    /// once per file version; live entries are kept.
    pub fn reload_if_changed(&self) -> Result<Option<RegistryReload>, RegistryError> {
        self.reload(false)
    }

    /// Force a re-read of `registry.json` regardless of its fingerprint (admin reload).
    pub fn reload_from_disk(&self) -> Result<RegistryReload, RegistryError> {
        Ok(self.reload(true)?.unwrap_or_default())
    }

    /// Reload under the registry lock (so it never interleaves with this process's own
    /// `persist`). Removed repos whose handle is busy stay registered (`deferred`) until a later
    /// reload; idle removed handles are closed outside the lock. Open handles of entries that
    /// are still registered are never touched.
    fn reload(&self, force: bool) -> Result<Option<RegistryReload>, RegistryError> {
        if !self.persist_metadata {
            return Ok(None);
        }
        let path = self.registry_path();
        let mut swaps: Vec<(Arc<RepoHandle>, Vec<AdapterSpec>)> = Vec::new();
        let (report, closed) = {
            let mut state = self.state();
            let current = FileFingerprint::of(&path).map_err(|source| RegistryError::Io {
                path: path.clone(),
                source: Arc::new(source),
            })?;
            if !state.watch.check(current.as_ref(), force) {
                return Ok(None);
            }
            let fresh = match load_entries(&self.config.data_dir) {
                Ok(fresh) => fresh,
                Err(e) => {
                    state.watch.rejected(&e);
                    return Err(e);
                }
            };
            let mut report = RegistryReload::default();
            let mut closed = Vec::new();
            let mut next = fresh.clone();
            for (repo_id, old) in &state.entries {
                if fresh.contains_key(repo_id) {
                    continue;
                }
                if state.open.get(repo_id).is_some_and(|o| !o.is_idle()) {
                    next.insert(repo_id.clone(), old.clone());
                    report.deferred.push(repo_id.clone());
                } else {
                    report.removed.push(repo_id.clone());
                }
            }
            for repo_id in &report.removed {
                if let Some(open) = state.open.remove(repo_id) {
                    closed.push(open.handle);
                }
            }
            report.added = fresh
                .keys()
                .filter(|id| !state.entries.contains_key(*id))
                .cloned()
                .collect();
            report.changed = fresh
                .iter()
                .filter(|(id, e)| state.entries.get(*id).is_some_and(|old| old != *e))
                .map(|(id, _)| id.clone())
                .collect();
            for repo_id in &report.changed {
                if let (Some(open), Some(entry)) = (state.open.get(repo_id), next.get(repo_id)) {
                    let specs = effective_adapters(entry, &self.config).clone();
                    if open.handle.adapter_specs() != specs {
                        swaps.push((Arc::clone(&open.handle), specs));
                    }
                }
            }
            state.entries = next;
            report.repo_count = state.entries.len();
            if report.deferred.is_empty() {
                state.watch.applied(current);
            } else {
                // Re-check this same file version on the next tick until the deferred removals
                // can be applied (their handles go idle).
                state.watch.attempted = None;
            }
            (report, closed)
        };
        drop(closed);
        for repo_id in &report.removed {
            self.events.remove(repo_id);
        }
        // An adapter set changed out of process (`sace-server repo add-adapter`): hot-swap the
        // open handle's routers (sidecars spawn outside the registry lock).
        for (handle, specs) in swaps {
            let root = handle.entry.repo_root.clone();
            match spawn_live_routers(
                &specs,
                root.as_deref(),
                handle.adapter_cache_dir(),
                handle.worker_count(),
                handle.layout(),
            ) {
                Ok((routers, workers)) => {
                    handle.install_tracked_routers(routers, specs, workers);
                }
                Err(e) => eprintln!(
                    "sace-server: keeping the live adapters of `{}`; respawn failed: {e}",
                    handle.repo_id()
                ),
            }
        }
        Ok(Some(report))
    }

    /// Reserve `repo_id` for one promotion so concurrent promotions of it are refused.
    fn reserve_promotion(&self, repo_id: &str) -> Result<PromotionReservation<'_>, PromotionError> {
        let mut state = self.state();
        if !state.promoting.insert(repo_id.to_string()) {
            return Err(PromotionError::InProgress(repo_id.to_string()));
        }
        Ok(PromotionReservation {
            registry: self,
            repo_id: repo_id.to_string(),
        })
    }

    /// Settle `repo_id`'s promotion journal, if any (see [`PromotionJournal`]): roll FORWARD
    /// (persist its adapter set) when its commit is on `main`, else discard it. Returns whether a
    /// journal was rolled forward.
    pub fn recover_promotion(&self, repo_id: &str) -> Result<bool, PromotionError> {
        if !self.persist_metadata {
            return Ok(false);
        }
        let path = promote::journal_path(&self.config.data_dir, repo_id);
        let Some(journal) = promote::read_journal(&path)? else {
            return Ok(false);
        };
        let Some(entry) = self.get_entry(repo_id) else {
            // Unregistered since: nothing to reconcile.
            promote::remove_journal(&path)?;
            return Ok(false);
        };
        let store = open_store(&entry, 4).map_err(|e| PromotionError::Store(e.to_string()))?;
        let landed = promote::ref_contains(
            &store,
            promote::PROMOTION_REF,
            &journal.commit_id,
            journal.seq,
        )?;
        drop(store);
        if landed {
            self.set_adapters(repo_id, journal.adapters, journal.pins)?;
        }
        promote::remove_journal(&path)?;
        Ok(landed)
    }

    /// Replace `repo_id`'s persisted adapter set (`registry.json`, atomically). `pins` override
    /// the entry's pins per language; pins of languages no longer in `adapters` are dropped (an
    /// older journal without pins keeps the existing ones).
    fn set_adapters(
        &self,
        repo_id: &str,
        adapters: Vec<AdapterSpec>,
        pins: BTreeMap<String, AdapterPin>,
    ) -> Result<(), PromotionError> {
        let mut state = self.state();
        let Some(entry) = state.entries.get_mut(repo_id) else {
            return Err(PromotionError::RepoNotFound(repo_id.to_string()));
        };
        let mut next_pins = entry.pins.clone();
        next_pins.extend(pins);
        next_pins.retain(|language, _| adapters.iter().any(|(l, _)| l == language));
        let previous = (
            std::mem::replace(&mut entry.adapters, adapters),
            std::mem::replace(&mut entry.pins, next_pins),
        );
        if let Err(e) = self.persist(&mut state) {
            if let Some(entry) = state.entries.get_mut(repo_id) {
                (entry.adapters, entry.pins) = previous;
            }
            return Err(PromotionError::Registry(e.to_string()));
        }
        Ok(())
    }

    /// Atomic live adapter promotion (`POST /v1/repos/{repo}/adapters`,
    /// `sace-server repo add-adapter`); see [`crate::promote`].
    ///
    /// Order (each step fail-closed, nothing mutated before step 5):
    /// 1. reserve the repo, open (and pin) its handle, reject already-registered languages;
    /// 2. spawn the new adapter(s) alone (rooted at a private scratch dir) and the full
    ///    post-promotion routers (guard + one per compiler worker), probing every sidecar;
    /// 3. when `promote`: [`promote::plan_promotion`] against `main` (byte-exact gate);
    /// 4. journal the commit id, then land ONE commit on `main` through the repo's writer
    ///    connection ([`promote::commit_promotion`]);
    /// 5. persist `registry.json`, hot-swap the handle's routers, remove the journal.
    pub fn add_adapters(
        &self,
        repo_id: &str,
        request: AddAdaptersRequest,
    ) -> Result<AddAdaptersOutcome, PromotionError> {
        validate_repo_id(repo_id)
            .map_err(|_| PromotionError::InvalidRepoId(repo_id.to_string()))?;
        if request.adapters.is_empty() {
            return Err(PromotionError::NoAdapters);
        }
        let _reservation = self.reserve_promotion(repo_id)?;
        self.recover_promotion(repo_id)?;
        let handle = self.open_or_get(repo_id).map_err(|e| match e {
            RegistryError::NotFound(id) => PromotionError::RepoNotFound(id),
            other => PromotionError::Registry(other.to_string()),
        })?;
        let existing = handle.adapter_specs();
        promote::check_new_languages(repo_id, &existing, &request.adapters)?;
        // The byte-exact gate below already runs the pinned copies of the new adapters.
        let mut request = request;
        let mut new_pins = BTreeMap::new();
        self.pin_specs(&mut request.adapters, &mut new_pins)
            .map_err(|e| PromotionError::Failed {
                path: format!("adapter:{}", join_languages_of(&request.adapters)),
                reason: e.to_string(),
            })?;
        let new_languages: BTreeSet<String> =
            request.adapters.iter().map(|(l, _)| l.clone()).collect();
        let mut combined = existing;
        combined.extend(request.adapters.iter().cloned());

        let scratch = ScratchDir::create(repo_id)?;
        let spawn_failed = |e: RegistryError| PromotionError::Failed {
            path: format!("adapter:{}", join_languages(&new_languages)),
            reason: e.to_string(),
        };
        let added = spawn_adapters_checked(&request.adapters, Some(scratch.path()), true)
            .map_err(spawn_failed)?;
        let root = handle.entry.repo_root.clone();
        let (routers, workers) = spawn_live_routers(
            &combined,
            root.as_deref(),
            handle.adapter_cache_dir(),
            handle.worker_count(),
            handle.layout(),
        )
        .map_err(spawn_failed)?;

        let plan: Option<PromotionPlan> = if request.promote {
            match handle.store().get_ref(promote::PROMOTION_REF) {
                Ok(head_id) => {
                    let store_err =
                        |e: sace_engine::StoreError| PromotionError::Store(e.to_string());
                    let commit = handle.store().get_commit(&head_id).map_err(store_err)?;
                    let snapshot = handle
                        .store()
                        .get_snapshot(&commit.snapshot_id)
                        .map_err(store_err)?;
                    Some(promote::plan_promotion(
                        (commit, snapshot),
                        routers.guard.as_ref(),
                        added.as_ref(),
                        &new_languages,
                        scratch.path(),
                    )?)
                }
                // No `main` yet: nothing to promote.
                Err(_) => None,
            }
        } else {
            None
        };
        drop(added);

        let journal_path = promote::journal_path(&self.config.data_dir, repo_id);
        let mut commit_id = None;
        let mut promoted: Vec<PromotedContainer> = Vec::new();
        let mut symbols_created = 0;
        if let Some(plan) = plan.filter(|p| !p.is_empty()) {
            let message = format!(
                "promote adapters {} on `{}`: {} container(s) re-parsed byte-exact",
                join_languages(&new_languages),
                promote::PROMOTION_REF,
                plan.promoted.len()
            );
            let persist = self.persist_metadata;
            let adapters_after = combined.clone();
            let pins_after = new_pins.clone();
            let mut intended: Option<Commit> = None;
            let now = self.clock.now_ms();
            let landed = handle.mcp().with_writer_store(|store| {
                let mut journal = |commit: &Commit| -> Result<(), PromotionError> {
                    intended = Some(commit.clone());
                    if !persist {
                        return Ok(());
                    }
                    let record = PromotionJournal {
                        version: promote::JOURNAL_FORMAT_VERSION,
                        repo_id: repo_id.to_string(),
                        adapters: adapters_after.clone(),
                        commit_id: commit.commit_id.clone(),
                        seq: commit.seq,
                        pins: pins_after.clone(),
                    };
                    let bytes = serde_json::to_vec_pretty(&record)
                        .map_err(|e| PromotionError::Registry(e.to_string()))?;
                    write_atomic(&journal_path, &bytes)
                        .map_err(|e| PromotionError::Registry(e.to_string()))
                };
                let result = promote::commit_promotion(
                    store,
                    &plan,
                    &request.agent_id,
                    &message,
                    Some(now),
                    &mut journal,
                );
                match (result, intended.take()) {
                    (Ok(commit), _) => Ok(commit),
                    // The store reported a failure: trust `main` itself, not the error. A
                    // commit that did reach `main` is kept (and rolled forward below).
                    (Err(e), Some(commit))
                        if promote::ref_contains(
                            &*store,
                            promote::PROMOTION_REF,
                            &commit.commit_id,
                            commit.seq,
                        )
                        .unwrap_or(false) =>
                    {
                        eprintln!(
                            "sace-server: promotion commit `{}` landed despite: {e}",
                            commit.commit_id
                        );
                        Ok(commit)
                    }
                    (Err(e), _) => Err(e),
                }
            });
            let landed = match landed {
                Ok(commit) => commit,
                Err(e) => {
                    // Nothing landed (`main` does not contain it): drop the intent.
                    promote::remove_journal(&journal_path)?;
                    return Err(e);
                }
            };
            commit_id = Some(landed.commit_id.clone());
            symbols_created = plan.symbols_created();
            promoted = plan.promoted;
            handle.events().publish(crate::events::RepoEvent::commit(
                &landed.commit_id,
                &request.agent_id,
                landed.written_symbols.iter().cloned().collect(),
            ));
        }
        // The journal (if any) still records the landed commit: a failure here is rolled
        // forward on the next start.
        self.set_adapters(repo_id, combined.clone(), new_pins)?;
        handle.install_tracked_routers(routers, combined.clone(), workers);
        promote::remove_journal(&journal_path)?;
        Ok(AddAdaptersOutcome {
            repo_id: repo_id.to_string(),
            adapters_added: request.adapters,
            adapters: combined,
            promoted_containers: promoted,
            symbols_created,
            commit_id,
        })
    }
}

/// Request of [`RepoRegistry::add_adapters`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AddAdaptersRequest {
    /// Parsed specs ([`promote::parse_adapter_specs`]).
    pub adapters: Vec<AdapterSpec>,
    /// Promote matching containers on `main` in place (default `true`).
    pub promote: bool,
    /// Author of the promotion commit.
    pub agent_id: String,
}

/// Result of a successful [`RepoRegistry::add_adapters`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AddAdaptersOutcome {
    pub repo_id: String,
    pub adapters_added: Vec<AdapterSpec>,
    /// The repo's full adapter set now (persisted and live).
    pub adapters: Vec<AdapterSpec>,
    pub promoted_containers: Vec<PromotedContainer>,
    pub symbols_created: usize,
    /// The promotion commit on `main` (`None` when nothing was promoted).
    pub commit_id: Option<String>,
}

fn join_languages(languages: &BTreeSet<String>) -> String {
    languages.iter().cloned().collect::<Vec<_>>().join(",")
}

fn join_languages_of(adapters: &[AdapterSpec]) -> String {
    join_languages(&adapters.iter().map(|(l, _)| l.clone()).collect())
}

/// One adapter of [`RepoRegistry::repin_adapters`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RepinOutcome {
    pub language: String,
    /// The pin it ran before (`None`: it was unpinned).
    pub previous_hash: Option<String>,
    pub hash: String,
    pub bundle: PathBuf,
    /// `false` when the source still matched the existing pin (nothing changed).
    pub changed: bool,
}

/// Bounded retries of an open that raced an adapter-set change ([`RegistryError::Stale`]).
const MAX_STALE_REOPENS: usize = 3;

/// Releases a promotion reservation on every exit path.
struct PromotionReservation<'a> {
    registry: &'a RepoRegistry,
    repo_id: String,
}

impl Drop for PromotionReservation<'_> {
    fn drop(&mut self) {
        self.registry.state().promoting.remove(&self.repo_id);
    }
}

/// Private (`0700`) scratch directory of one promotion, removed on drop.
struct ScratchDir(PathBuf);

impl ScratchDir {
    fn create(repo_id: &str) -> Result<Self, PromotionError> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "sace-promote-{repo_id}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        let mut builder = fs::DirBuilder::new();
        builder.recursive(true);
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder
            .create(&dir)
            .map_err(|e| PromotionError::Registry(format!("scratch `{}`: {e}", dir.display())))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Outcome of a [`RepoRegistry`] reload.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct RegistryReload {
    /// Repos newly registered on disk (served immediately).
    pub added: Vec<String>,
    /// Repos unregistered on disk (their idle handles were closed).
    pub removed: Vec<String>,
    /// Repos unregistered on disk but still in use: kept until a later reload.
    pub deferred: Vec<String>,
    /// Repos whose root / adapters changed (applied the next time their handle opens).
    pub changed: Vec<String>,
    /// Registered repos after the reload.
    pub repo_count: usize,
}

/// Name of the registry metadata file inside `data_dir`.
pub const REGISTRY_FILE: &str = "registry.json";

/// SACE ref `--import` seeds to mirror the Git remote's default branch (`pull_from_git`'s
/// default `tracking_ref`, #55).
pub const TRACKING_REF: &str = "origin-main";

/// Current on-disk format version of [`REGISTRY_FILE`].
pub const REGISTRY_FORMAT_VERSION: u32 = 1;

/// Longest accepted `repo_id` (keeps `{repo_id}.sace.db` far below every filesystem name limit).
pub const MAX_REPO_ID_LEN: usize = 128;

/// Validate a `repo_id`: 1..=[`MAX_REPO_ID_LEN`] chars of `[A-Za-z0-9._-]`, not starting with `.`
/// (so `.`, `..` and hidden files are impossible). No `/`, `\`, NUL or non-ASCII can appear, so the
/// id can never escape `data_dir` when it becomes the file name `{repo_id}.sace.db`.
pub fn validate_repo_id(repo_id: &str) -> Result<(), RegistryError> {
    let well_formed = !repo_id.is_empty()
        && repo_id.len() <= MAX_REPO_ID_LEN
        && !repo_id.starts_with('.')
        && repo_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'));
    if well_formed {
        Ok(())
    } else {
        Err(RegistryError::InvalidRepoId(repo_id.to_string()))
    }
}

/// Program of an in-process adapter route (`<lang>=builtin`, e.g. `markdown=builtin`).
pub const BUILTIN_ADAPTER: &str = adapter_catalog::BUILTIN_COMMAND;

/// Parse one adapter route in the exact `--adapter` syntax shared by `sace-server repo register`
/// and `POST /v1/repos` (`adapters`), so the two can never drift:
///
/// * `<lang>=builtin`: in-process adapter (`markdown`, `css`, `html`, `config`, `sql`, ...);
/// * `<lang>=<program>[,<arg>...]`: stdio sidecar argv split on `,`;
/// * `<lang>=["<program>","<arg>",...]`: stdio sidecar JSON argv (arguments containing `,`).
///
/// Returns the persisted `(language, [program, args...])` form. Whether a `builtin` language is
/// implemented is checked when the adapters are spawned (import / first open), exactly as for the
/// CLI.
pub fn parse_adapter_spec(spec: &str) -> Result<(String, Vec<String>), RegistryError> {
    let invalid = |reason: String| RegistryError::InvalidAdapterSpec {
        spec: spec.to_string(),
        reason,
    };
    let (language, command) = spec
        .split_once('=')
        .ok_or_else(|| invalid("missing `=`".to_string()))?;
    let language = language.trim();
    if language.is_empty() {
        return Err(invalid("empty language name".to_string()));
    }
    let command = command.trim();
    let argv: Vec<String> = if command.starts_with('[') {
        serde_json::from_str(command)
            .map_err(|e| invalid(format!("invalid JSON argv array: {e}")))?
    } else {
        command.split(',').map(str::to_string).collect()
    };
    if argv.first().is_none_or(|program| program.trim().is_empty()) {
        return Err(invalid("empty command".to_string()));
    }
    Ok((language.to_string(), argv))
}

/// [`parse_adapter_spec`] over every spec, in order; a language routed twice is refused (the
/// router would silently keep only one of them).
pub fn parse_adapter_specs<S: AsRef<str>>(
    specs: &[S],
) -> Result<Vec<(String, Vec<String>)>, RegistryError> {
    let mut seen = BTreeSet::new();
    specs
        .iter()
        .map(|spec| {
            let (language, argv) = parse_adapter_spec(spec.as_ref())?;
            if !seen.insert(language.clone()) {
                return Err(RegistryError::InvalidAdapterSpec {
                    spec: spec.as_ref().to_string(),
                    reason: format!("language `{language}` is routed more than once"),
                });
            }
            Ok((language, argv))
        })
        .collect()
}

/// `true` for an in-process route (`<lang>=builtin`); `false` for a stdio sidecar command, which
/// runs a program on the server host.
pub fn is_builtin_adapter(command: &[String]) -> bool {
    matches!(command, [program] if program == BUILTIN_ADAPTER)
}

/// Every failure the registry can report.
#[derive(Debug, Clone, thiserror::Error)]
pub enum RegistryError {
    #[error(
        "invalid repo_id `{0}`: expected 1..=128 chars of [A-Za-z0-9._-] not starting with `.`"
    )]
    InvalidRepoId(String),
    #[error("repo `{0}` is not registered")]
    NotFound(String),
    #[error("repo `{0}` is already registered")]
    AlreadyRegistered(String),
    #[error("repo `{0}` is in use (active transactions or outstanding handles)")]
    Busy(String),
    #[error("registry is at capacity: {max_open} repos open and none is idle")]
    Saturated { max_open: usize },
    #[error("db_path of repo `{repo_id}` must be `{}`", expected.display())]
    DbPathMismatch { repo_id: String, expected: PathBuf },
    #[error("repo `{0}` has no language adapters configured for import")]
    NoAdapters(String),
    #[error("repo `{0}` database already has a `main` ref; register it instead of importing")]
    AlreadyImported(String),
    #[error(
        "invalid adapter spec `{spec}`: {reason} (expected <lang>=builtin, <lang>=<program>[,<arg>...] or <lang>=[\"<program>\",\"<arg>\",...])"
    )]
    InvalidAdapterSpec { spec: String, reason: String },
    #[error("language adapter error: {0}")]
    Adapter(String),
    #[error("store error for repo `{repo_id}`: {message}")]
    Store { repo_id: String, message: String },
    #[error("i/o error on `{}`: {source}", path.display())]
    Io {
        path: PathBuf,
        source: Arc<std::io::Error>,
    },
    #[error("invalid registry metadata `{}`: {message}", path.display())]
    Metadata { path: PathBuf, message: String },
    #[error("opening repo `{0}` was interrupted; retry")]
    OpenInterrupted(String),
    /// A handle was opened from an adapter set that changed meanwhile (retried internally).
    #[error("repo `{0}` changed its adapter set while opening; retry")]
    Stale(String),
    /// Copying an adapter bundle into the data dir failed (issue #139).
    #[error("adapter pinning failed: {0}")]
    Pin(String),
}

/// Registry tuning knobs.
#[derive(Debug, Clone)]
pub struct RegistryConfig {
    pub data_dir: PathBuf,
    /// Upper bound on simultaneously open repo handles (values below 1 behave as 1).
    pub max_open_repos: usize,
    /// Snapshot cache capacity of each repo's `SqliteStore`.
    pub store_cache_cap: usize,
    pub default_lease_ms: u64,
    pub compiler: CompilerPoolConfig,
    /// Idle sidecar lifetime in seconds. Zero disables idle reaping.
    pub adapter_idle_secs: u64,
    /// Replay ring size of each repo's [`EventBus`].
    pub event_ring_capacity: usize,
    /// Live broadcast depth of each repo's [`EventBus`].
    pub event_broadcast_capacity: usize,
    /// Adapters used by [`RepoRegistry::import_repo`].
    pub default_adapters: Vec<(String, Vec<String>)>,
    /// Route MCP `commit` through the pooled two-phase committer (lock-free parallel Phase 1,
    /// serialized Phase 2); `0` uses the engine's single-lock O(k) delta commit instead (for
    /// debugging). On a repo's `SqliteStore` every two-phase step is `O(k)` (closure slices +
    /// [`sace_engine::commit::phase2_cas_delta`]), so the symbol count only caps full-snapshot
    /// stores. Default [`DEFAULT_TWO_PHASE_MAX_SYMBOLS`] (unlimited).
    pub two_phase_max_symbols: usize,
    /// Soft tx-size advisory threshold of every repo's MCP server (`serve --tx-warn-threshold`,
    /// `0` = off): staging calls on a tx holding at least this many staged items carry a
    /// non-blocking `result.warnings` advisory. Default
    /// [`sace_mcp::stage_batch::DEFAULT_TX_WARN_THRESHOLD`].
    pub tx_warn_threshold: usize,
    /// Concurrent Cargo `run_tests` slots per repo (`serve --test-slots`, values below 1 behave
    /// as 1): slot `i` builds into its own warm `CARGO_TARGET_DIR`
    /// (`<isolated_cargo_target_dir>/slot-<i>`), so up to this many Cargo runs of one repo
    /// overlap without ever sharing a target dir; non-Cargo runs never take one. Default
    /// [`crate::default_test_slots`].
    pub test_slots_per_repo: usize,
    /// Process-wide 3-lane admission controller (issue #101) shared by every repo's MCP
    /// runtime: `run_tests` is the `Test` lane, `commit` / `preview_tx` the `Compile` lane, every
    /// other tool `FastAst`. Default [`crate::scheduler::LaneScheduler::unbounded`] (never
    /// binds); `serve` installs a `--memory-budget-mb` one driven by the pressure loop.
    pub scheduler: Arc<crate::scheduler::LaneScheduler>,
    /// Group-commit batching window in ms (`serve --group-commit-window-ms`); default
    /// [`crate::group_commit::DEFAULT_GROUP_COMMIT_WINDOW_MS`] (`0`: no timer, zero light-load
    /// lag). See [`RegistryConfig::group_commit_config`].
    pub group_commit_window_ms: u64,
    /// Maximum txs per group-commit batch (`serve --group-commit-max-batch`); default
    /// [`crate::group_commit::DEFAULT_GROUP_COMMIT_MAX_BATCH`].
    pub group_commit_max_batch: usize,
    /// Stateless remote compiler workers (`serve --remote-workers`): when set, every compiler-pool
    /// slot runs its Phase 1 `validate_scoped` on them
    /// ([`crate::remote_worker::RemoteCompilerAdapter`]), failing closed; `None` validates locally.
    pub remote_workers: Option<Arc<crate::remote_worker::RemoteWorkerPool>>,
    /// Pin stdio adapter bundles into `{data_dir}/adapters/` when a repo is registered,
    /// imported or gains adapters (issue #139, see [`crate::adapter_pin`]). Off for library and
    /// test registries; `sace-server serve` and `repo register|add-adapter` turn it on unless
    /// `--no-pin` is given.
    pub pin_adapters: bool,
    /// Shutdown admission gate of every repo's test target directories, shared with the
    /// server's [`crate::scratch_maintenance::ScratchMaintenance`] (a fresh open gate by default).
    pub test_targets: Arc<crate::scratch_maintenance::TestTargetGate>,
    /// Opt every repo's MCP servers in to sweeping orphaned scratch dirs on `gc_sweep`
    /// (`sace-server serve`); `None` (the default) for library and test registries.
    pub scratch_gc: Option<sace_mcp::scratch_gc::ScratchGcConfig>,
}

/// Default idle sidecar lifetime in seconds.
pub const DEFAULT_ADAPTER_IDLE_SECS: u64 = 600;

/// Default [`RegistryConfig::two_phase_max_symbols`]: unlimited (the two-phase commit is `O(k)`
/// on `SqliteStore`; `0` still disables it).
pub const DEFAULT_TWO_PHASE_MAX_SYMBOLS: usize = usize::MAX;

impl RegistryConfig {
    pub fn new(data_dir: impl Into<PathBuf>) -> Self {
        Self {
            data_dir: data_dir.into(),
            max_open_repos: 64,
            store_cache_cap: 32,
            default_lease_ms: 15 * 60 * 1000,
            compiler: CompilerPoolConfig::default(),
            adapter_idle_secs: DEFAULT_ADAPTER_IDLE_SECS,
            event_ring_capacity: RING_CAPACITY,
            event_broadcast_capacity: BROADCAST_CAPACITY,
            default_adapters: Vec::new(),
            two_phase_max_symbols: DEFAULT_TWO_PHASE_MAX_SYMBOLS,
            tx_warn_threshold: sace_mcp::stage_batch::DEFAULT_TX_WARN_THRESHOLD,
            test_slots_per_repo: crate::default_test_slots(),
            scheduler: Arc::new(crate::scheduler::LaneScheduler::unbounded()),
            group_commit_window_ms: crate::group_commit::DEFAULT_GROUP_COMMIT_WINDOW_MS,
            group_commit_max_batch: crate::group_commit::DEFAULT_GROUP_COMMIT_MAX_BATCH,
            remote_workers: None,
            pin_adapters: false,
            test_targets: Arc::new(crate::scratch_maintenance::TestTargetGate::new()),
            scratch_gc: None,
        }
    }

    /// The [`crate::group_commit::GroupCommitConfig`] every repo's group committer
    /// ([`crate::compiler_pool::RepoCommitter::group_committer`]) is built with.
    pub fn group_commit_config(&self) -> crate::group_commit::GroupCommitConfig {
        crate::group_commit::GroupCommitConfig {
            window_ms: self.group_commit_window_ms,
            max_batch_size: self.group_commit_max_batch.max(1),
        }
    }
}

/// Result of a successful [`RepoRegistry::import_repo`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportOutcome {
    pub entry: RepoEntry,
    /// Root commit now at the repo's `main` ref.
    pub commit_id: String,
}

type AdapterWorkers = BTreeMap<String, Vec<Arc<StdioAdapter>>>;

struct LiveAdapterStatus {
    specs: Vec<AdapterSpec>,
    workers: AdapterWorkers,
}

/// Direct stdio sidecar residency for one registered language.
#[derive(Debug, Clone, Serialize)]
pub struct AdapterResidency {
    pub language: String,
    /// `active`, `sleeping`, `builtin`, or `unavailable`.
    pub state: &'static str,
    pub live_pids: usize,
    /// Last use in milliseconds from the process-local monotonic epoch.
    pub last_used_ms: Option<u64>,
    pub idle_ttl_secs: u64,
    /// Resident bytes of the sidecars themselves, excluding their compiler descendants.
    pub rss_bytes: u64,
}

pub struct RepoHandle {
    entry: RepoEntry,
    store: Arc<SqliteStore>,
    /// Polyglot adapter for commit guards / one-off analysis (pool workers have their own): the
    /// [`AdapterSlot`] `guard_slot`, so a live promotion swaps it in place.
    adapter: Arc<dyn LanguageAdapter>,
    guard_slot: Arc<AdapterSlot>,
    admitted_guard_adapter: AdapterSlot,
    /// Fast AST staging lane (issue #100): the [`AdapterSlot`] `fast_slot`, its own sidecar set
    /// (never a compiler-pool worker), so staging never waits for a slow `validate_scoped`.
    fast_adapter: Arc<dyn LanguageAdapter>,
    fast_slot: Arc<AdapterSlot>,
    /// One slot per compiler-pool worker (each owns its own sidecar set).
    worker_slots: Vec<Arc<AdapterSlot>>,
    /// `{data_dir}/adapter-cache/{repo_id}`: per-slot private scratch / target dirs
    /// ([`adapter_slot_dirs`]), `None` without a data dir.
    adapter_cache: Option<PathBuf>,
    /// The adapter set the slots route to right now (== the persisted entry's, once settled).
    live_adapters: Mutex<LiveAdapterStatus>,
    adapter_idle_secs: u64,
    /// The `sace.toml` adapter layout (#142) read from `main` when the handle opened; respawned
    /// routers (hot swap, `add-adapter`) reuse it.
    layout: RepoLayout,
    tx_store: Arc<DurableTxStore>,
    compiler_pool: Arc<CompilerPool>,
    events: Arc<EventBus>,
    active_txs: AtomicUsize,
    /// MCP JSON-RPC runtime (open MCP txs, warning cursors) over its own writer connection.
    mcp: crate::repo_backend::McpRuntime,
    /// This repo's queued `run_tests` jobs (`queue_on_busy`) and their FIFO dispatcher; the
    /// durable gates live in the repo DB (`tx_test_gates`). Dropped with the handle.
    test_queue: Arc<crate::repo_backend::queued_tests::Queue>,
}

impl std::fmt::Debug for RepoHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RepoHandle")
            .field("entry", &self.entry)
            .field("store", &self.store)
            .field("tx_store", &self.tx_store)
            .field("compiler_pool", &self.compiler_pool)
            .field("events", &self.events)
            .field("active_txs", &self.active_txs)
            .finish_non_exhaustive()
    }
}

impl RepoHandle {
    /// Configure the repo's lazy adapter slots and wire its runtime.
    fn open(
        entry: RepoEntry,
        store: SqliteStore,
        events: Arc<EventBus>,
        config: &RegistryConfig,
        clock: &Arc<dyn Clock>,
    ) -> Result<Self, RegistryError> {
        let adapters = effective_adapters(&entry, config).clone();
        let root = entry.repo_root.as_deref();
        let adapter_cache = adapter_cache_root(&config.data_dir, &entry.repo_id);
        // `sace.toml` (#142) at `main`, read from the snapshot, never from the checkout.
        let layout = RepoLayout::at_ref(&store, "main", &entry.repo_id);
        let (routers, health_workers) = spawn_live_routers(
            &adapters,
            root,
            adapter_cache.as_deref(),
            config.compiler.max_workers.max(1),
            &layout,
        )?;
        let guard_slot = Arc::new(AdapterSlot::new(routers.guard));
        let fast_slot = Arc::new(AdapterSlot::new(routers.fast));
        let worker_slots: Vec<Arc<AdapterSlot>> = routers
            .workers
            .into_iter()
            .map(|w| Arc::new(AdapterSlot::new(w)))
            .collect();
        let compiler_pool = CompilerPool::new(config.compiler.clone(), |i| {
            worker_slots.get(i).map_or_else(
                || {
                    let adapter: Arc<dyn LanguageAdapter> = guard_slot.clone();
                    adapter
                },
                |slot| {
                    let worker: Arc<dyn LanguageAdapter> = slot.clone();
                    let Some(remote) = &config.remote_workers else {
                        return worker;
                    };
                    // Phase 1 validation runs on the stateless remote workers (fail-closed);
                    // analysis, projection and impact stay on this slot's local router.
                    let remote_worker: Arc<dyn LanguageAdapter> =
                        Arc::new(crate::remote_worker::RemoteCompilerAdapter::new(
                            worker,
                            Arc::clone(remote),
                        ));
                    remote_worker
                },
            )
        })
        .with_repo(&entry.repo_id);
        let activity = compiler_pool.validation_activity();
        let scheduler = Some(Arc::clone(&config.scheduler));
        let adapter: Arc<dyn LanguageAdapter> =
            Arc::new(guard_slot.tracked_validation(activity.clone(), scheduler.clone()));
        let fast_adapter: Arc<dyn LanguageAdapter> =
            Arc::new(fast_slot.tracked_validation(activity.clone(), scheduler));
        // The legacy commit and non-Tokio preview already hold Compile admission.
        let admitted_guard_adapter = guard_slot.tracked_validation(activity, None);
        let mcp = crate::repo_backend::McpRuntime::open(
            &entry,
            &compiler_pool,
            &adapter,
            clock,
            config.default_lease_ms,
            config.two_phase_max_symbols,
            config.tx_warn_threshold,
        )?
        .with_test_slots(config.test_slots_per_repo)
        .with_scheduler(Arc::clone(&config.scheduler))
        .with_test_targets(Arc::clone(&config.test_targets))
        .with_scratch_gc(config.scratch_gc.clone())
        .with_local_config_path(
            config
                .data_dir
                .join(sace_mcp::repo_config::local_file_name(&entry.repo_id)),
        );
        let store = Arc::new(store);
        let tx_store = DurableTxStore::new(
            Arc::clone(&store),
            Arc::clone(clock),
            config.default_lease_ms,
        )
        .with_idempotency_ttl(crate::tx_store::DURABLE_RECORD_TTL_MS);
        let test_queue = Arc::new(crate::repo_backend::queued_tests::Queue::new(Arc::clone(
            tx_store.store(),
        )));
        let handle = Self {
            entry,
            store,
            adapter,
            guard_slot,
            admitted_guard_adapter,
            fast_adapter,
            fast_slot,
            worker_slots,
            adapter_cache,
            live_adapters: Mutex::new(LiveAdapterStatus {
                specs: adapters,
                workers: health_workers,
            }),
            adapter_idle_secs: config.adapter_idle_secs,
            layout,
            tx_store: Arc::new(tx_store),
            compiler_pool: Arc::new(compiler_pool),
            events,
            active_txs: AtomicUsize::new(0),
            mcp,
            test_queue,
        };
        // Crash recovery (Model 20 `invAckedStageDurable`): a fresh runtime re-opens every live
        // durable MCP tx under its own id with its last acknowledged staged state.
        handle.hydrate_mcp_txs().map_err(|e| RegistryError::Store {
            repo_id: handle.entry.repo_id.clone(),
            message: format!("re-opening durable MCP transactions: {e}"),
        })?;
        Ok(handle)
    }

    /// This repo's MCP JSON-RPC runtime (see [`crate::repo_backend`]).
    pub fn mcp(&self) -> &crate::repo_backend::McpRuntime {
        &self.mcp
    }

    /// This repo's queued `run_tests` jobs ([`crate::repo_backend::queued_tests::Queue`]).
    pub(crate) fn test_queue(&self) -> &Arc<crate::repo_backend::queued_tests::Queue> {
        &self.test_queue
    }

    pub fn repo_id(&self) -> &str {
        &self.entry.repo_id
    }

    /// This repo's entry with its LIVE adapter set.
    pub fn entry(&self) -> RepoEntry {
        RepoEntry {
            adapters: self.adapter_specs(),
            ..self.entry.clone()
        }
    }

    /// The adapter set this handle routes to right now.
    pub fn adapter_specs(&self) -> Vec<AdapterSpec> {
        self.live_adapters
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .specs
            .clone()
    }

    /// Last health observed by the built-in routes and stdio supervisors.
    pub fn adapter_health(&self) -> Vec<(String, &'static str)> {
        let live = self
            .live_adapters
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        live.specs
            .iter()
            .map(|(language, command)| {
                let observed = live.workers.get(language).and_then(|workers| {
                    workers.iter().map(|worker| worker.health().status()).max()
                });
                let health = match observed {
                    Some(sace_adapter_stdio::StdioHealthState::Sleeping) => "healthy",
                    Some(observed) => observed.name(),
                    None if is_builtin_adapter(command) => "healthy",
                    None => "unknown",
                };
                (language.clone(), health)
            })
            .collect()
    }

    /// Snapshot of the current sidecar processes, without opening a repo or starting any worker.
    pub fn adapter_residency(&self) -> Vec<AdapterResidency> {
        let (specs, workers) = {
            let live = self
                .live_adapters
                .lock()
                .unwrap_or_else(PoisonError::into_inner);
            (live.specs.clone(), live.workers.clone())
        };
        specs
            .into_iter()
            .map(|(language, command)| {
                let slots = workers.get(&language).into_iter().flatten();
                let pids: Vec<u32> = slots.clone().filter_map(|slot| slot.child_pid()).collect();
                let state = if !pids.is_empty() {
                    "active"
                } else if is_builtin_adapter(&command) {
                    "builtin"
                } else if slots.clone().any(|slot| {
                    slot.health().status() == sace_adapter_stdio::StdioHealthState::Unavailable
                }) {
                    "unavailable"
                } else {
                    "sleeping"
                };
                AdapterResidency {
                    language,
                    state,
                    live_pids: pids.len(),
                    last_used_ms: slots.filter_map(|slot| slot.last_used_ms()).max(),
                    idle_ttl_secs: self.adapter_idle_secs,
                    rss_bytes: crate::metrics::adapter_rss_bytes(&pids),
                }
            })
            .collect()
    }

    /// Reap idle stdio processes. Busy slots are skipped, including during cold startup.
    pub fn reap_idle_adapters(&self) -> usize {
        if self.adapter_idle_secs == 0 {
            return 0;
        }
        let workers = self
            .live_adapters
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .workers
            .clone();
        let ttl = std::time::Duration::from_secs(self.adapter_idle_secs);
        workers
            .values()
            .flatten()
            .filter(|slot| slot.reap_idle(ttl))
            .count()
    }

    /// Compiler-pool workers (each owns one adapter router).
    pub fn worker_count(&self) -> usize {
        self.worker_slots.len()
    }

    /// Hot-swap every router of this handle (guard + workers) to `routers`, now serving
    /// `specs`. Open transactions, leases, the writer connection and the event bus are kept;
    /// calls already running finish on the routers they started with.
    pub fn install_routers(&self, routers: LiveRouters, specs: Vec<AdapterSpec>) {
        self.install_tracked_routers(routers, specs, AdapterWorkers::new());
    }

    fn install_tracked_routers(
        &self,
        routers: LiveRouters,
        specs: Vec<AdapterSpec>,
        workers: AdapterWorkers,
    ) {
        let mut live = self
            .live_adapters
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let fallback = Arc::clone(&routers.guard);
        for (i, slot) in self.worker_slots.iter().enumerate() {
            let next = routers
                .workers
                .get(i)
                .map_or_else(|| Arc::clone(&fallback), Arc::clone);
            drop(slot.swap(next));
        }
        drop(self.fast_slot.swap(routers.fast));
        drop(self.guard_slot.swap(routers.guard));
        *live = LiveAdapterStatus { specs, workers };
    }

    /// The dedicated fast AST staging adapter (issue #100): `stage_batch` / `write_symbol` /
    /// `create_symbol` parse and analyze here, never on a compiler-pool worker.
    pub fn fast_adapter(&self) -> &Arc<dyn LanguageAdapter> {
        &self.fast_adapter
    }

    /// `{data_dir}/adapter-cache/{repo_id}`: root of every router slot's private scratch /
    /// target dirs ([`adapter_slot_dirs`]); `None` without a data dir.
    pub fn adapter_cache_dir(&self) -> Option<&Path> {
        self.adapter_cache.as_deref()
    }

    /// The `sace.toml` adapter layout this handle's routers were spawned with (#142).
    pub fn layout(&self) -> &RepoLayout {
        &self.layout
    }

    pub fn store(&self) -> &Arc<SqliteStore> {
        &self.store
    }

    pub fn adapter(&self) -> &Arc<dyn LanguageAdapter> {
        &self.adapter
    }

    pub(crate) fn admitted_guard_adapter(&self) -> &dyn LanguageAdapter {
        &self.admitted_guard_adapter
    }

    pub fn tx_store(&self) -> &Arc<DurableTxStore> {
        &self.tx_store
    }

    pub fn compiler_pool(&self) -> &Arc<CompilerPool> {
        &self.compiler_pool
    }

    /// This repo's commit / invalidation event bus. It is owned by the registry's [`EventHub`],
    /// so seq numbering and live subscribers survive LRU eviction of the handle.
    pub fn events(&self) -> &Arc<EventBus> {
        &self.events
    }

    /// Record an in-flight (request-scoped) transaction; blocks LRU eviction until released.
    /// Durable leased txs in [`Self::tx_store`] block eviction on their own.
    pub fn tx_opened(&self) {
        self.active_txs.fetch_add(1, Ordering::AcqRel);
    }

    /// Record that a transaction finished (commit, abort or lease expiry); saturates at 0.
    pub fn tx_closed(&self) {
        let _ = self
            .active_txs
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1));
    }

    pub fn active_txs(&self) -> usize {
        self.active_txs.load(Ordering::Acquire)
    }
}

/// One open handle plus its LRU stamp.
#[derive(Debug)]
struct OpenRepo {
    handle: Arc<RepoHandle>,
    last_used: u64,
}

impl OpenRepo {
    /// Idle = no handle held outside the registry, no in-flight tx and no durable leased tx
    /// (a tx-store read error counts as busy).
    fn is_idle(&self) -> bool {
        Arc::strong_count(&self.handle) == 1
            && self.handle.active_txs() == 0
            && self
                .handle
                .tx_store
                .list_active(None)
                .is_ok_and(|txs| txs.is_empty())
    }
}

#[derive(Debug, Default)]
struct RegistryState {
    entries: BTreeMap<String, RepoEntry>,
    open: BTreeMap<String, OpenRepo>,
    in_flight: BTreeMap<String, Arc<PendingOpen>>,
    /// Repo ids reserved by an in-flight import.
    importing: BTreeSet<String>,
    /// Repo ids reserved by an in-flight adapter promotion.
    promoting: BTreeSet<String>,
    /// Monotonic LRU counter (deterministic; no wall clock).
    tick: u64,
    /// `registry.json` version last applied / attempted (live reload).
    watch: WatchState,
}

impl RegistryState {
    fn next_tick(&mut self) -> u64 {
        self.tick += 1;
        self.tick
    }
}

/// On-disk form of one registered repo (`db_path` is re-derived on load, never trusted).
#[derive(Debug, Serialize, Deserialize)]
struct PersistedRepo {
    repo_id: String,
    #[serde(default)]
    repo_root: Option<PathBuf>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    auto_sync_secs: Option<u64>,
    #[serde(default)]
    adapters: Vec<(String, Vec<String>)>,
    /// Absent in registries written before pinning (#139): those adapters run unpinned.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pins: BTreeMap<String, AdapterPin>,
}

#[derive(Debug, Serialize, Deserialize)]
struct RegistryFile {
    version: u32,
    repos: Vec<PersistedRepo>,
}

impl Default for RepoRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for RepoRegistry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RepoRegistry")
            .field("config", &self.config)
            .finish_non_exhaustive()
    }
}

/// Releases an import reservation on every exit path.
struct ImportReservation<'a> {
    registry: &'a RepoRegistry,
    repo_id: String,
}

impl Drop for ImportReservation<'_> {
    fn drop(&mut self) {
        self.registry.state().importing.remove(&self.repo_id);
    }
}

fn db_path_in(data_dir: &Path, repo_id: &str) -> PathBuf {
    data_dir.join(format!("{repo_id}.sace.db"))
}

fn open_store(entry: &RepoEntry, cache_cap: usize) -> Result<SqliteStore, RegistryError> {
    if let Some(dir) = entry.db_path.parent() {
        fs::create_dir_all(dir).map_err(|source| RegistryError::Io {
            path: dir.to_path_buf(),
            source: Arc::new(source),
        })?;
    }
    SqliteStore::open(&entry.db_path, cache_cap).map_err(|e| RegistryError::Store {
        repo_id: entry.repo_id.clone(),
        message: e.to_string(),
    })
}

/// Spawn one stdio sidecar per `(language, [program, args...])` behind a polyglot router (an
/// empty config yields an empty router that reports every language as unsupported).
/// `("markdown", ["builtin"])` wraps the router in [`sace_adapter_md::MarkdownOverlay`] so `.md`
/// and `.mdc` docs see code symbols for cross-references without spawning a subprocess.
/// `("text", ["builtin"])` / `("text", ["builtin:.lean", ".qnt"])` registers the lossless
/// [`sace_adapter_text::TextAdapter`] as the router's FALLBACK: it only gets files it selects that
/// no configured specific adapter (or the Markdown overlay) owns; without it, files and symbols
/// of unconfigured languages keep failing closed.
#[cfg(test)]
fn spawn_adapters(
    adapters: &[(String, Vec<String>)],
    repo_root: Option<&Path>,
) -> Result<Box<dyn LanguageAdapter>, RegistryError> {
    spawn_adapters_checked(adapters, repo_root, false)
}

/// [`spawn_adapters`] shaped by `layout` (a repo's `sace.toml`, #142).
pub fn spawn_adapters_with_layout(
    adapters: &[(String, Vec<String>)],
    repo_root: Option<&Path>,
    layout: &RepoLayout,
) -> Result<Box<dyn LanguageAdapter>, RegistryError> {
    spawn_adapters_with_env(adapters, repo_root, false, &[], None, None, layout)
}

/// Refuse an import whose `sace.toml` names paths the imported snapshot lacks, or that no
/// adapter imported (so it would never be validated on commit).
fn check_imported_config(layout: &RepoLayout, snapshot: &Snapshot) -> Result<(), RegistryError> {
    let Some(config) = layout.config() else {
        return Ok(());
    };
    if snapshot
        .containers
        .values()
        .all(|c| c.path_meta != CONFIG_PATH)
    {
        return Err(RegistryError::Adapter(format!(
            "{CONFIG_PATH} is in the checkout but no adapter imported it: register the built-in \
             config adapter (`--adapter config=builtin`) so it is part of the graph and checked \
             on every commit"
        )));
    }
    let paths = snapshot
        .containers
        .values()
        .map(|c| c.path_meta.clone())
        .collect();
    let dangling = config.dangling_paths(&paths);
    if dangling.is_empty() {
        Ok(())
    } else {
        Err(RegistryError::Adapter(format!(
            "{CONFIG_PATH} names paths the imported snapshot does not hold:\n{}",
            sace_mcp::repo_config::render_issues(CONFIG_PATH, &dangling)
        )))
    }
}

/// The adapter set a handle of `entry` serves (`config.default_adapters` when it has none).
fn effective_adapters<'a>(
    entry: &'a RepoEntry,
    config: &'a RegistryConfig,
) -> &'a Vec<AdapterSpec> {
    if entry.adapters.is_empty() {
        &config.default_adapters
    } else {
        &entry.adapters
    }
}

/// Resolve the adapters for a new CLI or REST registration and persist the selected routes.
pub fn registration_adapters(
    mut adapters: Vec<AdapterSpec>,
    defaults: &[AdapterSpec],
    default_text_fallback: bool,
) -> Vec<AdapterSpec> {
    if adapters.is_empty() {
        adapters.extend_from_slice(defaults);
    }
    if default_text_fallback
        && !adapters
            .iter()
            .any(|(language, _)| language == sace_adapter_text::LANGUAGE)
    {
        adapters.push((
            sace_adapter_text::LANGUAGE.to_owned(),
            vec![sace_adapter_text::CATCH_ALL_BUILTIN.to_owned()],
        ));
    }
    adapters
}

/// The routers of one repo handle: the commit guard, the dedicated fast AST staging lane and one
/// per compiler-pool worker. Lightweight adapters share the guard slot across compiler workers.
pub struct LiveRouters {
    pub guard: Arc<dyn LanguageAdapter>,
    /// Fast AST staging lane (issue #100): `stage_batch` / `write_symbol` / `create_symbol`
    /// parse and analyze here, NEVER on a compiler-pool worker, so staging answers in
    /// milliseconds even while every worker sits in a slow `validate_scoped`.
    pub fast: Arc<dyn LanguageAdapter>,
    pub workers: Vec<Arc<dyn LanguageAdapter>>,
}

impl std::fmt::Debug for LiveRouters {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LiveRouters")
            .field("workers", &self.workers.len())
            .finish_non_exhaustive()
    }
}

/// Adapter-cache slot of the commit guard router.
pub const GUARD_SLOT: &str = "guard";

/// Adapter-cache slot of the fast AST staging router.
pub const FAST_SLOT: &str = "fast";

/// Adapter-cache slot of compiler-pool worker `index` (`w0`, `w1`, ...).
pub fn worker_slot(index: usize) -> String {
    format!("w{index}")
}

/// Private `(SACE_RS_SCRATCH_DIR, SACE_RS_TARGET_DIR)` of router `slot` under a repo's adapter
/// cache root (`{data_dir}/adapter-cache/{repo_id}`): `{root}/{slot}/scratch` and
/// `{root}/{slot}/target`. Every slot (guard, fast lane, each compiler worker) owns its own pair,
/// so concurrent `validate_scoped` calls never serialize on (or contaminate) a shared mirror's
/// `.sace.lock` / `.sace-target.lock`.
pub fn adapter_slot_dirs(cache_root: &Path, slot: &str) -> (PathBuf, PathBuf) {
    let base = cache_root.join(slot);
    (base.join("scratch"), base.join("target"))
}

/// `{data_dir}/adapter-cache/{repo_id}` made absolute (a relative `--data-dir` must not become a
/// relative `CARGO_TARGET_DIR` resolved against a sidecar's or cargo's own working directory), or
/// `None` for a registry without a data dir.
pub fn adapter_cache_root(data_dir: &Path, repo_id: &str) -> Option<PathBuf> {
    if data_dir.as_os_str().is_empty() {
        return None;
    }
    let root = data_dir.join("adapter-cache").join(repo_id);
    Some(std::path::absolute(&root).unwrap_or(root))
}

/// Spawn the router of slot `slot`. With `cache_root` and at least one stdio sidecar or
/// in-process Rust adapter, that slot's private scratch / target dirs ([`adapter_slot_dirs`])
/// are created and handed to its sidecars as `SACE_RS_SCRATCH_DIR` / `SACE_RS_TARGET_DIR` and
/// to its `rust=builtin` adapter directly, so the guard, the fast lane and every compiler
/// worker keep isolated Cargo mirrors and target dirs.
fn spawn_slot_router(
    adapters: &[AdapterSpec],
    repo_root: Option<&Path>,
    cache_root: Option<&Path>,
    slot: &str,
    workers: &mut AdapterWorkers,
    layout: &RepoLayout,
) -> Result<Arc<dyn LanguageAdapter>, RegistryError> {
    let needs_slot_dirs = adapters.iter().any(|(language, command)| {
        !is_builtin_adapter(command)
            || matches!(
                adapter_catalog::builtin_wiring(language),
                Some(Wiring::Rust)
            )
    });
    let mut env: Vec<(String, String)> = Vec::new();
    let mut slot_dirs = None;
    if let Some(root) = cache_root.filter(|_| needs_slot_dirs) {
        let (scratch, target) = adapter_slot_dirs(root, slot);
        for dir in [&scratch, &target] {
            fs::create_dir_all(dir).map_err(|source| RegistryError::Io {
                path: dir.clone(),
                source: Arc::new(source),
            })?;
        }
        env.push((
            "SACE_RS_SCRATCH_DIR".to_owned(),
            scratch.to_string_lossy().into_owned(),
        ));
        env.push((
            "SACE_RS_TARGET_DIR".to_owned(),
            target.to_string_lossy().into_owned(),
        ));
        slot_dirs = Some((scratch, target));
    }
    Ok(Arc::from(spawn_adapters_with_env(
        adapters,
        repo_root,
        false,
        &env,
        Some((slot, workers)),
        slot_dirs.as_ref(),
        layout,
    )?))
}

/// Configure lazy guard, fast AST and compiler worker routers for `adapters`. With
/// `cache_root` ([`adapter_cache_root`]) every slot gets its own scratch / target dirs
/// ([`adapter_slot_dirs`]: `guard`, `fast`, `w0`, `w1`, ...).
fn spawn_live_routers(
    adapters: &[AdapterSpec],
    repo_root: Option<&Path>,
    cache_root: Option<&Path>,
    workers: usize,
    layout: &RepoLayout,
) -> Result<(LiveRouters, AdapterWorkers), RegistryError> {
    let mut health = AdapterWorkers::new();
    let mut spawn =
        |slot: &str| spawn_slot_router(adapters, repo_root, cache_root, slot, &mut health, layout);
    let guard = spawn(GUARD_SLOT)?;
    let fast = spawn(FAST_SLOT)?;
    let workers = (0..workers.max(1))
        .map(|i| spawn(&worker_slot(i)))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((
        LiveRouters {
            guard,
            fast,
            workers,
        },
        health,
    ))
}

/// [`spawn_adapters`]; with `probe`, every stdio sidecar must also answer one side-effect-free
/// `classify_compat` round trip (a sidecar that exits, hangs up or speaks no protocol fails
/// here, before anything is mutated).
pub(crate) fn spawn_adapters_checked(
    adapters: &[(String, Vec<String>)],
    repo_root: Option<&Path>,
    probe: bool,
) -> Result<Box<dyn LanguageAdapter>, RegistryError> {
    spawn_adapters_with_env(
        adapters,
        repo_root,
        probe,
        &[],
        None,
        None,
        &RepoLayout::default(),
    )
}

/// Spawn every adapter of `adapters` (rooted at `repo_root`) and require each stdio sidecar to
/// answer its startup probe, then stop them again: the `adapters` check of
/// `sace-server doctor --runtime` (#141). Nothing is registered or mutated.
pub fn probe_adapters(
    adapters: &[AdapterSpec],
    repo_root: Option<&Path>,
) -> Result<(), RegistryError> {
    spawn_adapters_checked(adapters, repo_root, true).map(drop)
}

/// [`spawn_adapters_checked`] whose stdio sidecars additionally receive `extra_env` (e.g. a
/// router slot's private `SACE_RS_SCRATCH_DIR` / `SACE_RS_TARGET_DIR`) and whose in-process
/// Rust adapter uses `slot_dirs` (that slot's private `(scratch, target)` pair).
fn spawn_adapters_with_env(
    adapters: &[(String, Vec<String>)],
    repo_root: Option<&Path>,
    probe: bool,
    extra_env: &[(String, String)],
    mut live_slot: Option<(&str, &mut AdapterWorkers)>,
    slot_dirs: Option<&(PathBuf, PathBuf)>,
    layout: &RepoLayout,
) -> Result<Box<dyn LanguageAdapter>, RegistryError> {
    let mut owned_env: Vec<(String, String)> = Vec::with_capacity(extra_env.len() + 1);
    if let Some(root) = repo_root {
        owned_env.push((
            "SACE_REPO_ROOT".to_owned(),
            root.to_string_lossy().into_owned(),
        ));
    }
    owned_env.extend(extra_env.iter().cloned());
    let mut router = RouterAdapter::new();
    if let Some(filter) = layout.path_filter() {
        router.set_path_filter(filter);
    }
    let mut enable_markdown = false;
    for (language, command) in adapters {
        let Some((program, args)) = command.split_first() else {
            return Err(RegistryError::Adapter(format!(
                "adapter `{language}` has an empty command"
            )));
        };
        if language == sace_adapter_text::LANGUAGE
            && let Some(text) = sace_adapter_text::TextAdapter::from_builtin_command(program, args)
        {
            let mut text =
                text.map_err(|e| RegistryError::Adapter(format!("adapter `{language}`: {e}")))?;
            if !layout.text_include().is_empty() {
                let specs: Vec<String> = text
                    .patterns()
                    .iter()
                    .map(ToString::to_string)
                    .chain(layout.text_include().iter().cloned())
                    .collect();
                text = sace_adapter_text::TextAdapter::with_patterns(specs)
                    .map(|t| t.with_max_file_bytes(text.max_file_bytes()))
                    .map_err(|e| {
                        RegistryError::Adapter(format!("{CONFIG_PATH} text include: {e}"))
                    })?;
            }
            router.register_fallback(language.clone(), Box::new(text));
            router.set_import_path_discovery(language, sace_mcp::text_import_candidates);
            continue;
        }
        if program.starts_with("builtin:") {
            return Err(RegistryError::Adapter(format!(
                "adapter `{language}`: only `{}=builtin` takes a pattern list",
                sace_adapter_text::LANGUAGE
            )));
        }
        if program == BUILTIN_ADAPTER && args.is_empty() {
            match adapter_catalog::builtin_wiring(language) {
                Some(Wiring::TypeScript) => {
                    let mut adapter = repo_root
                        .map_or_else(sace_adapter_ts::TsAdapter::default, |root| {
                            sace_adapter_ts::TsAdapter::with_repo_root(root.to_path_buf())
                        });
                    let configured = layout.config().and_then(|config| config.adapter(language));
                    if let Some(project) = configured.and_then(|c| c.project.as_deref()) {
                        adapter = adapter.with_layout_project(PathBuf::from(project));
                    }
                    if let Some(checker) = configured.and_then(|c| c.checker.as_deref()) {
                        let checker = checker.parse::<sace_adapter_ts::Checker>().map_err(|e| {
                            RegistryError::Adapter(format!(
                                "{CONFIG_PATH} [adapters.{language}] checker: {e}"
                            ))
                        })?;
                        adapter = adapter.with_checker(checker);
                    }
                    router.register(language.clone(), Box::new(adapter));
                }
                Some(Wiring::MarkdownOverlay) => enable_markdown = true,
                Some(Wiring::Router(build)) => router.register(language.clone(), build()),
                Some(Wiring::Sfc) => register_sfc(&mut router, adapters, repo_root),
                Some(Wiring::Python) => {
                    router.register(
                        language.clone(),
                        Box::new(sace_adapter_py::PyAdapter::new()),
                    );
                }
                Some(Wiring::Rust) => {
                    let (scratch, target) = slot_dirs.cloned().unzip();
                    router.register(
                        language.clone(),
                        Box::new(sace_adapter_rs::RustAdapter::new(
                            repo_root, scratch, target,
                        )),
                    );
                }
                // `text=builtin` was dispatched above (it is the router's fallback).
                Some(Wiring::TextFallback) | None => {
                    return Err(RegistryError::Adapter(format!(
                        "adapter {language} does not have a builtin implementation (supported: {})",
                        adapter_catalog::builtin_languages_list()
                    )));
                }
            }
            continue;
        }
        let arg_refs: Vec<&str> = args.iter().map(String::as_str).collect();
        let mode = adapter_catalog::soundness(language);
        let mut sidecar_env = owned_env.clone();
        sidecar_env.extend(layout.sidecar_env(language, repo_root));
        let envs: Vec<(&str, &str)> = sidecar_env
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect();
        if let Some((slot, workers)) = &mut live_slot {
            let slots = workers.entry(language.clone()).or_default();
            let child = if *slot != GUARD_SLOT
                && *slot != FAST_SLOT
                && adapter_catalog::shared_across_workers(language)
                && let Some(guard) = slots.first()
            {
                Arc::clone(guard)
            } else {
                let declared = adapter_catalog::auxiliary_files(language);
                let child = Arc::new(
                    StdioAdapter::lazy_with_env(language.clone(), mode, program, &arg_refs, &envs)
                        .with_auxiliary_discovery(declared, slots.first().map(Arc::as_ref)),
                );
                slots.push(Arc::clone(&child));
                child
            };
            router.register_shared_with_mode(language.clone(), child, mode);
            continue;
        }
        let child = StdioAdapter::spawn_with_env(language.clone(), mode, program, &arg_refs, &envs)
            .map_err(|e| {
                RegistryError::Adapter(format!("failed to spawn `{language}` adapter: {e}"))
            })?;
        if probe {
            let face = Contract::new(language.clone(), String::new());
            let reply = child
                .call_raw(
                    "classify_compat",
                    serde_json::json!({ "old": face, "new": face }),
                )
                .map_err(|e| {
                    RegistryError::Adapter(format!(
                        "`{language}` adapter failed its startup probe: {e}"
                    ))
                })?;
            if reply.get("compat").is_none() {
                return Err(RegistryError::Adapter(format!(
                    "`{language}` adapter answered its startup probe without `compat`: {reply}"
                )));
            }
        }
        router.register_with_mode(language.clone(), Box::new(child), mode);
    }
    for (language, command) in adapters {
        if command.as_slice() == ["builtin"] && language != sace_adapter_text::LANGUAGE {
            router.set_import_path_discovery(language, sace_mcp::git_import_candidates);
        }
    }
    if enable_markdown {
        // The overlay owns `.md` / `.mdc`: the text fallback must never import them too.
        router.reserve_language("markdown");
        let mut md = sace_adapter_md::MarkdownAdapter::from_env().map_err(|e| {
            RegistryError::Adapter(format!("invalid markdown adapter configuration: {e}"))
        })?;
        if let Some(root_path) = repo_root {
            md = md.with_repo_root(root_path.to_path_buf());
        }
        let mut overlay = sace_adapter_md::MarkdownOverlay::new(Box::new(router), md);
        // The overlay wraps the router from the outside, so it takes the same `sace.toml` scope.
        if let Some(filter) = layout.path_filter() {
            overlay = overlay.with_path_filter(filter);
        }
        Ok(Box::new(overlay))
    } else {
        Ok(Box::new(router))
    }
}

/// Load and validate `{data_dir}/registry.json` (missing file = empty registry).
fn load_entries(data_dir: &Path) -> Result<BTreeMap<String, RepoEntry>, RegistryError> {
    let path = data_dir.join(REGISTRY_FILE);
    let bytes = match fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(BTreeMap::new()),
        Err(source) => {
            return Err(RegistryError::Io {
                path,
                source: Arc::new(source),
            });
        }
    };
    let bad = |message: String| RegistryError::Metadata {
        path: path.clone(),
        message,
    };
    let file: RegistryFile = serde_json::from_slice(&bytes).map_err(|e| bad(e.to_string()))?;
    if file.version != REGISTRY_FORMAT_VERSION {
        return Err(bad(format!(
            "unsupported version {} (expected {REGISTRY_FORMAT_VERSION})",
            file.version
        )));
    }
    let mut entries = BTreeMap::new();
    for repo in file.repos {
        validate_repo_id(&repo.repo_id).map_err(|e| bad(e.to_string()))?;
        let entry = RepoEntry {
            db_path: db_path_in(data_dir, &repo.repo_id),
            repo_id: repo.repo_id.clone(),
            repo_root: repo.repo_root,
            auto_sync_secs: repo.auto_sync_secs,
            adapters: repo.adapters,
            pins: repo.pins,
        };
        if entries.insert(repo.repo_id.clone(), entry).is_some() {
            return Err(bad(format!("duplicate repo_id `{}`", repo.repo_id)));
        }
    }
    Ok(entries)
}

/// Crash-safe replace: readers see either the old or the new file, never a torn one. The temp
/// file is unique per process and write (`{name}.{pid}.{seq}.tmp`), so the server and an
/// out-of-process `sace-server repo register` never interleave bytes in one temp file, and it is
/// created `0600` on Unix (the registry lists repo roots and adapter command lines).
pub(crate) fn write_atomic(path: &Path, bytes: &[u8]) -> Result<(), RegistryError> {
    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let mut tmp_name = path
        .file_name()
        .map(std::ffi::OsStr::to_os_string)
        .unwrap_or_default();
    tmp_name.push(format!(".{}.{seq}.tmp", std::process::id()));
    let tmp = path.with_file_name(tmp_name);
    if let Err(source) = write_synced_private(&tmp, bytes) {
        let _ = fs::remove_file(&tmp);
        return Err(RegistryError::Io {
            path: tmp,
            source: Arc::new(source),
        });
    }
    if let Err(source) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(RegistryError::Io {
            path: path.to_path_buf(),
            source: Arc::new(source),
        });
    }
    if let Some(dir) = path.parent() {
        fsync_dir(dir);
    }
    Ok(())
}

/// Create `tmp` exclusively (`0600` on Unix), write `bytes` and `fsync` it. The name carries this
/// process's pid and an in-process sequence, so an existing file can only be a crashed earlier
/// process's leftover (pid reuse): it is replaced once.
fn write_synced_private(tmp: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = match options.open(tmp) {
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            fs::remove_file(tmp)?;
            options.open(tmp)?
        }
        other => other?,
    };
    file.write_all(bytes)?;
    file.sync_all()
}

/// Best effort: persist a rename / unlink in `dir` (directory fsync is unsupported on some
/// platforms, e.g. Windows).
pub(crate) fn fsync_dir(dir: &Path) {
    if let Ok(dir) = fs::File::open(dir) {
        let _ = dir.sync_all();
    }
}

type PendingOpen = std::sync::OnceLock<Result<Arc<RepoHandle>, RegistryError>>;

/// Unpublish the attempt and release every follower, including if the opener unwinds.
struct OpenFlight<'a> {
    registry: &'a RepoRegistry,
    repo_id: &'a str,
    pending: &'a PendingOpen,
    outcome: Option<Result<Arc<RepoHandle>, RegistryError>>,
}

impl Drop for OpenFlight<'_> {
    fn drop(&mut self) {
        self.registry.state().in_flight.remove(self.repo_id);
        let _ = self.pending.set(
            self.outcome
                .take()
                .unwrap_or_else(|| Err(RegistryError::OpenInterrupted(self.repo_id.to_string()))),
        );
    }
}

#[cfg(test)]
mod sfc_registry_tests {
    use super::{register_sfc, spawn_adapters};
    use sace_engine::RouterAdapter;

    #[test]
    fn builtin_sfc_claims_all_three_framework_extensions() {
        let adapter = spawn_adapters(&[("sfc".into(), vec!["builtin".into()])], None)
            .expect("SFC is a built-in adapter");
        for (path, language) in [
            ("App.vue", "vue"),
            ("App.svelte", "svelte"),
            ("App.astro", "astro"),
        ] {
            assert_eq!(adapter.language_for_path(path).as_deref(), Some(language));
        }
    }

    #[test]
    fn explicit_dialect_route_wins_over_sfc_builtin() {
        let mut router =
            RouterAdapter::new().with("vue", Box::new(sace_adapter_html::HtmlAdapter::new()));
        let configured = [("vue".into(), vec!["external-vue-adapter".into()])];
        register_sfc(&mut router, &configured, None);
        assert_eq!(
            router
                .adapter_for("vue")
                .map(sace_engine::LanguageAdapter::language),
            Some("html")
        );
        assert_eq!(
            router
                .adapter_for("svelte")
                .map(sace_engine::LanguageAdapter::language),
            Some("svelte"),
        );
    }
}

#[test]
fn typescript_builtin_routes_ts_and_js_in_process_and_keeps_explicit_stdio() {
    let builtin = parse_adapter_specs(&["typescript=builtin"]).unwrap();
    let native = spawn_adapters_checked(&builtin, None, true).unwrap();
    for path in [
        "src/index.ts",
        "src/app.tsx",
        "src/script.mjs",
        "src/helper.cjs",
    ] {
        assert_eq!(
            native.language_for_path(path).as_deref(),
            Some("typescript")
        );
    }
    assert!(
        native
            .validation_auxiliary_files()
            .iter()
            .any(|file| file == "tsconfig.*.json")
    );
    let missing =
        parse_adapter_specs(&["typescript=sace-test-missing-typescript-stdio-command"]).unwrap();
    let error = spawn_adapters_checked(&missing, None, true).err().unwrap();
    assert!(error.to_string().contains("failed to spawn"));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::events::RepoEvent;
    use sace_engine::SimClock;

    /// Fresh, empty per-test directory (no wall clock: pid + test name make it unique).
    fn test_dir(name: &str) -> PathBuf {
        let dir = std::env::temp_dir()
            .join("sace-registry-tests")
            .join(format!("{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn registry(dir: &Path, max_open: usize) -> RepoRegistry {
        let mut config = RegistryConfig::new(dir);
        config.max_open_repos = max_open;
        RepoRegistry::open(config, Arc::new(SimClock::new(1_700_000_000_000))).unwrap()
    }

    fn register(reg: &RepoRegistry, repo_id: &str) {
        reg.register_repo(reg.new_entry(repo_id, None, Vec::new()).unwrap())
            .unwrap();
    }

    /// #258 / #264: `[adapters.typescript] checker` reaches the built-in TypeScript adapter:
    /// `tsc` validates with the project's own `tsc` although a project `tsgo` is installed (and
    /// would win under the default `auto`); an unknown value is refused when adapters spawn.
    #[cfg(unix)]
    #[test]
    fn the_typescript_checker_of_sace_toml_selects_the_compiler() {
        use std::os::unix::fs::PermissionsExt as _;
        let dir = test_dir("ts-checker");
        let bin = dir.join("node_modules/.bin");
        fs::create_dir_all(&bin).unwrap();
        fs::write(
            dir.join("fixture.ts"),
            "export function checked(): number {\n    return 1;\n}\n",
        )
        .unwrap();
        for (tool, code) in [("tsgo", "9998"), ("tsc", "9999")] {
            let path = bin.join(tool);
            fs::write(
                &path,
                format!(
                    "#!/bin/sh\necho 'fixture.ts(2,5): error TS{code}: project {tool}'\nexit 2\n"
                ),
            )
            .unwrap();
            fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        }
        let adapters = vec![("typescript".to_owned(), vec!["builtin".to_owned()])];
        let verdict = |toml: Option<&str>| {
            let config = toml.map(|text| sace_mcp::repo_config::RepoConfig::parse(text).unwrap());
            let adapter =
                spawn_adapters_with_layout(&adapters, Some(&dir), &RepoLayout::new(config))
                    .unwrap();
            let snapshot = adapter
                .import_files(&dir.to_string_lossy(), &["fixture.ts".to_owned()])
                .unwrap();
            let checked = snapshot
                .live_symbols()
                .find(|(_, symbol)| symbol.display_name == "checked")
                .map(|(id, _)| id.clone())
                .unwrap();
            let diagnostics = adapter
                .validate_scoped(&snapshot, &BTreeSet::from([checked]))
                .unwrap_err();
            assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
            diagnostics[0].message.clone()
        };
        assert!(verdict(None).contains("TS9998: project tsgo"));
        let pinned = verdict(Some("[adapters.typescript]\nchecker = \"tsc\"\n"));
        assert!(pinned.contains("TS9999: project tsc"), "{pinned}");
        let array = verdict(Some(
            "[[adapters]]\nlang = \"typescript\"\nchecker = \"tsgo\"\n",
        ));
        assert!(array.contains("TS9998: project tsgo"), "{array}");
        assert_eq!(
            sace_mcp::repo_config::TYPESCRIPT_CHECKERS,
            sace_adapter_ts::Checker::NAMES,
            "sace.toml accepts exactly the adapter's checkers"
        );
        for name in sace_adapter_ts::Checker::NAMES {
            assert_eq!(
                name.parse::<sace_adapter_ts::Checker>().unwrap().as_str(),
                name
            );
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn git_import_uses_configured_merge_base_from_a_feature_checkout() {
        let dir = test_dir("feature-import");
        let repo = dir.join("repo");
        fs::create_dir(&repo).unwrap();
        let git = |args: &[&str]| {
            let output = sace_host::command("git")
                .current_dir(&repo)
                .args(["-c", "user.name=SACE", "-c", "user.email=test@sace.invalid"])
                .args(["-c", "commit.gpgsign=false"])
                .args(args)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            String::from_utf8(output.stdout).unwrap().trim().to_owned()
        };
        git(&["init", "-qb", "develop"]);
        fs::write(repo.join("base.md"), "# Base\n").unwrap();
        fs::write(
            repo.join("sace.toml"),
            "[bridges.git]\nbranch = \"develop\"\ntracking_ref = \"mirror\"\n",
        )
        .unwrap();
        git(&["add", "."]);
        git(&["commit", "-qm", "base"]);
        let baseline = git(&["rev-parse", "HEAD"]);
        git(&["switch", "-qc", "feature"]);
        fs::write(repo.join("feature.md"), "# Feature\n").unwrap();
        git(&["add", "."]);
        git(&["commit", "-qm", "feature"]);

        let reg = registry(&dir.join("store"), 1);
        let imported = reg
            .import_repo_with_adapters(
                "demo",
                &repo,
                "agent",
                vec![
                    ("markdown".into(), argv(&[BUILTIN_ADAPTER])),
                    ("config".into(), argv(&[BUILTIN_ADAPTER])),
                ],
            )
            .unwrap();
        let store = open_store(&imported.entry, 8).unwrap();
        assert_eq!(
            store.get_git_ref_cursor("mirror").unwrap(),
            Some((baseline, imported.commit_id.clone()))
        );
        let commit = store.get_commit(&imported.commit_id).unwrap();
        let paths = store
            .container_paths_in_snapshot(&commit.snapshot_id)
            .unwrap();
        assert!(paths.contains("base.md"));
        assert!(!paths.contains("feature.md"));
        assert_eq!(git(&["branch", "--show-current"]), "feature");
        drop(store);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn git_import_seeds_tracking_ref_when_default_branch_is_master() {
        let dir = test_dir("master-only-import");
        let repo = dir.join("repo");
        fs::create_dir(&repo).unwrap();
        let git = |args: &[&str]| {
            let output = sace_host::command("git")
                .current_dir(&repo)
                .args(["-c", "user.name=SACE", "-c", "user.email=test@sace.invalid"])
                .args(["-c", "commit.gpgsign=false"])
                .args(args)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            String::from_utf8(output.stdout).unwrap().trim().to_owned()
        };
        git(&["init", "-qb", "master"]);
        fs::write(repo.join("notes.txt"), "hello\n").unwrap();
        git(&["add", "."]);
        git(&["commit", "-qm", "seed"]);
        let head = git(&["rev-parse", "HEAD"]);

        let reg = registry(&dir.join("store"), 1);
        let imported = reg
            .import_repo_with_adapters(
                "demo",
                &repo,
                "agent",
                vec![("text".into(), argv(&[BUILTIN_ADAPTER]))],
            )
            .unwrap();
        let store = open_store(&imported.entry, 8).unwrap();
        assert_eq!(store.get_ref("origin-main").unwrap(), imported.commit_id);
        assert_eq!(
            store.get_git_ref_cursor("origin-main").unwrap(),
            Some((head, imported.commit_id))
        );
        drop(store);
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn failed_cold_open_can_be_retried() {
        let dir = test_dir("cold-open-retry");
        let reg = registry(&dir, 1);
        register(&reg, "repo");
        let db_path = reg.db_path_for("repo").unwrap();
        fs::create_dir(&db_path).unwrap();
        assert!(matches!(
            reg.open_or_get("repo"),
            Err(RegistryError::Store { .. })
        ));
        assert!(!reg.state().in_flight.contains_key("repo"));
        fs::remove_dir(&db_path).unwrap();
        assert!(reg.open_or_get("repo").is_ok());
    }

    #[test]
    fn aborted_cold_open_releases_followers_and_clears_the_slot() {
        let dir = test_dir("cold-open-unwind");
        let reg = registry(&dir, 1);
        register(&reg, "repo");
        let pending = Arc::new(PendingOpen::new());
        reg.state()
            .in_flight
            .insert("repo".to_string(), Arc::clone(&pending));
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _flight = OpenFlight {
                registry: &reg,
                repo_id: "repo",
                pending: &pending,
                outcome: None,
            };
            std::panic::resume_unwind(Box::new("opener panicked"));
        }));
        assert!(unwind.is_err());
        assert!(matches!(
            pending.get(),
            Some(Err(RegistryError::OpenInterrupted(repo))) if repo == "repo"
        ));
        assert!(!reg.state().in_flight.contains_key("repo"));
        assert!(reg.open_or_get("repo").is_ok());
    }

    fn event(commit_id: &str) -> RepoEvent {
        RepoEvent::commit(commit_id, "agent", Vec::new())
    }

    /// Names of the `*.tmp` files left in `dir`, sorted.
    fn temp_files(dir: &Path) -> Vec<String> {
        let mut names: Vec<String> = fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|name| Path::new(name).extension().is_some_and(|ext| ext == "tmp"))
            .collect();
        names.sort();
        names
    }

    fn argv(parts: &[&str]) -> Vec<String> {
        parts.iter().map(ToString::to_string).collect()
    }

    #[test]
    fn adapter_specs_parse_builtins_csv_and_json_argv() {
        for language in ["markdown", "css", "html", "config", "sql"] {
            let parsed = parse_adapter_spec(&format!("{language}={BUILTIN_ADAPTER}")).unwrap();
            assert_eq!(
                parsed,
                (language.to_string(), argv(&[BUILTIN_ADAPTER])),
                "{language}"
            );
            assert!(is_builtin_adapter(&parsed.1), "{language}");
        }
        let rust = parse_adapter_spec("rust=sace-rust-adapter").unwrap();
        assert_eq!(rust, ("rust".to_string(), argv(&["sace-rust-adapter"])));
        assert!(!is_builtin_adapter(&rust.1));
        // `builtin` with arguments is a stdio program literally named `builtin`.
        assert!(!is_builtin_adapter(
            &parse_adapter_spec("css=builtin,x").unwrap().1
        ));
        assert_eq!(
            parse_adapter_spec(" typescript = node,adapters/ts/dist/index.js,--stdio ").unwrap(),
            (
                "typescript".to_string(),
                argv(&["node", "adapters/ts/dist/index.js", "--stdio"])
            )
        );
        // JSON argv keeps arguments containing `,` and `=` intact.
        assert_eq!(
            parse_adapter_spec(r#"python=["python3","-m","sace_py","--flags=a,b"]"#).unwrap(),
            (
                "python".to_string(),
                argv(&["python3", "-m", "sace_py", "--flags=a,b"])
            )
        );
        for bad in [
            "",
            "markdown",
            "=builtin",
            "  =node",
            "rust=",
            "rust= ",
            "rust=,arg",
            "go=[]",
            r#"go=[""]"#,
            "go=[not json",
            r#"go=["sace-go",1]"#,
        ] {
            assert!(
                matches!(
                    parse_adapter_spec(bad),
                    Err(RegistryError::InvalidAdapterSpec { .. })
                ),
                "{bad:?} must be rejected"
            );
        }
    }

    #[test]
    fn adapter_spec_lists_keep_order_and_refuse_duplicate_languages() {
        let parsed =
            parse_adapter_specs(&["markdown=builtin", "rust=sace-rust", "sql=builtin"]).unwrap();
        let languages: Vec<&str> = parsed.iter().map(|(l, _)| l.as_str()).collect();
        assert_eq!(languages, ["markdown", "rust", "sql"]);
        assert_eq!(parse_adapter_specs::<&str>(&[]).unwrap(), Vec::new());
        let err = parse_adapter_specs(&["css=builtin", "css=sace-css"]).unwrap_err();
        assert!(
            matches!(&err, RegistryError::InvalidAdapterSpec { spec, .. } if spec == "css=sace-css"),
            "{err}"
        );
        assert!(err.to_string().contains("routed more than once"), "{err}");
    }

    #[test]
    fn persisted_registry_is_private_atomic_and_round_trips_adapters() {
        let dir = test_dir("adapter-persist");
        let adapters = parse_adapter_specs(&[
            "markdown=builtin",
            r#"go=["sace-go","--stdio"]"#,
            "rust=sace-rust,--x",
        ])
        .unwrap();
        let reg = registry(&dir, 4);
        reg.register_repo(reg.new_entry("svc", None, adapters.clone()).unwrap())
            .unwrap();
        // Live immediately: no restart, no reload needed.
        assert_eq!(reg.get_entry("svc").unwrap().adapters, adapters);
        assert_eq!(temp_files(&dir), Vec::<String>::new(), "no temp file left");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(dir.join(REGISTRY_FILE))
                .unwrap()
                .permissions()
                .mode();
            assert_eq!(mode & 0o777, 0o600, "registry.json must be owner-only");
        }
        let raw: serde_json::Value =
            serde_json::from_slice(&fs::read(dir.join(REGISTRY_FILE)).unwrap()).unwrap();
        assert_eq!(
            raw["repos"][0]["adapters"],
            serde_json::json!([
                ["markdown", ["builtin"]],
                ["go", ["sace-go", "--stdio"]],
                ["rust", ["sace-rust", "--x"]]
            ])
        );
        assert_eq!(
            registry(&dir, 4).get_entry("svc").unwrap().adapters,
            adapters
        );

        // A crashed writer's leftover temp file (same pid + sequence) never blocks a write.
        let stale = dir.join("stale.json.tmp");
        fs::write(&stale, b"torn").unwrap();
        write_synced_private(&stale, b"fresh").unwrap();
        assert_eq!(fs::read(&stale).unwrap(), b"fresh");
        fs::remove_file(&stale).unwrap();
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn registering_merges_out_of_process_registrations_instead_of_clobbering_them() {
        let dir = test_dir("merge-before-persist");
        let server = registry(&dir, 4);
        register(&server, "served");
        // `sace-server repo register` from another process while the server runs.
        let cli = registry(&dir, 4);
        register(&cli, "from-cli");
        // The server's next write (e.g. `POST /v1/repos`) keeps the CLI's repo on disk and live.
        register(&server, "from-rest");
        let ids = |reg: &RepoRegistry| -> Vec<String> {
            reg.list().into_iter().map(|e| e.repo_id).collect()
        };
        assert_eq!(ids(&server), ["from-cli", "from-rest", "served"]);
        assert_eq!(ids(&registry(&dir, 4)), ["from-cli", "from-rest", "served"]);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn rejects_invalid_repo_ids_without_touching_disk() {
        let dir = test_dir("invalid-ids");
        let reg = registry(&dir.join("data"), 4);
        let long = "a".repeat(MAX_REPO_ID_LEN + 1);
        for bad in [
            "../escape",
            "..",
            ".",
            "",
            ".hidden",
            "a/b",
            "a\\b",
            "/abs",
            "nul\0byte",
            "spa ce",
            "répo",
            long.as_str(),
        ] {
            assert!(
                matches!(validate_repo_id(bad), Err(RegistryError::InvalidRepoId(_))),
                "{bad:?} must be rejected"
            );
            assert!(matches!(
                reg.new_entry(bad, None, Vec::new()),
                Err(RegistryError::InvalidRepoId(_))
            ));
            assert!(matches!(
                reg.open_or_get(bad),
                Err(RegistryError::InvalidRepoId(_))
            ));
            assert!(matches!(
                reg.unregister_repo(bad),
                Err(RegistryError::InvalidRepoId(_))
            ));
        }
        // A hand-built entry smuggling a traversal id (or a foreign db_path) is refused too.
        let smuggled = RepoEntry {
            repo_id: "../escape".to_string(),
            db_path: dir.join("escape.sace.db"),
            repo_root: None,
            auto_sync_secs: None,
            adapters: Vec::new(),
            pins: BTreeMap::new(),
        };
        assert!(matches!(
            reg.register_repo(smuggled.clone()),
            Err(RegistryError::InvalidRepoId(_))
        ));
        assert!(matches!(
            reg.import_snapshot(smuggled, "agent", Snapshot::default()),
            Err(RegistryError::InvalidRepoId(_))
        ));
        let mut redirected = reg.new_entry("ok", None, Vec::new()).unwrap();
        redirected.db_path = dir.join("elsewhere.sace.db");
        assert!(matches!(
            reg.register_repo(redirected),
            Err(RegistryError::DbPathMismatch { .. })
        ));
        assert!(!dir.join("escape.sace.db").exists());
        assert!(!dir.join("elsewhere.sace.db").exists());
        assert!(reg.list().is_empty());
        for good in ["acme-api_v2.1", "A", "repo..dots", "-dash"] {
            validate_repo_id(good).unwrap();
        }
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn two_repos_use_isolated_databases_and_never_contend() {
        let dir = test_dir("isolation");
        let reg = registry(&dir, 8);
        let alpha = reg
            .import_snapshot(
                reg.new_entry("alpha", None, Vec::new()).unwrap(),
                "agent-a",
                Snapshot::default(),
            )
            .unwrap();
        let beta = reg
            .import_snapshot(
                reg.new_entry("beta", None, Vec::new()).unwrap(),
                "agent-b",
                Snapshot::default(),
            )
            .unwrap();
        assert_ne!(alpha.commit_id, beta.commit_id);
        assert_eq!(alpha.entry.db_path, dir.join("alpha.sace.db"));
        assert_eq!(beta.entry.db_path, dir.join("beta.sace.db"));

        let ha = reg.open_or_get("alpha").unwrap();
        let hb = reg.open_or_get("beta").unwrap();
        assert!(Arc::ptr_eq(&ha, &reg.open_or_get("alpha").unwrap()));
        assert!(!Arc::ptr_eq(ha.store(), hb.store()));
        assert!(!Arc::ptr_eq(ha.tx_store(), hb.tx_store()));
        assert!(!Arc::ptr_eq(ha.compiler_pool(), hb.compiler_pool()));
        assert_eq!(ha.store().get_ref("main").unwrap(), alpha.commit_id);
        assert_eq!(hb.store().get_ref("main").unwrap(), beta.commit_id);
        let (alpha_root, _) = ha.store().head_snapshot("main").unwrap();
        assert_eq!(alpha_root.agent_id, "agent-a");

        // Event buses are per repo.
        assert!(!Arc::ptr_eq(ha.events(), hb.events()));
        assert_eq!(ha.events().publish(event("c1")), 1);
        let (seen_a, _) = ha.events().replay_since(0);
        assert_eq!(seen_a.len(), 1);
        assert_eq!(seen_a[0].repo_id, "alpha");
        assert_eq!(hb.events().head_seq(), 0);
        assert!(hb.events().replay_since(0).0.is_empty());

        // Concurrent writers on the two repos: separate DB files, so no SQLITE_BUSY ever.
        std::thread::scope(|s| {
            for (entry, head) in [
                (&alpha.entry, &alpha.commit_id),
                (&beta.entry, &beta.commit_id),
            ] {
                s.spawn(move || {
                    let mut writer = SqliteStore::open(&entry.db_path, 4).unwrap();
                    for i in 0..50 {
                        writer
                            .cas_ref(&format!("{}/{i}", entry.repo_id), None, head.clone())
                            .unwrap();
                    }
                });
            }
        });
        assert!(ha.store().get_ref("alpha/49").is_ok());
        assert!(hb.store().get_ref("beta/49").is_ok());
        assert!(ha.store().get_ref("beta/0").is_err());
        assert!(hb.store().get_ref("alpha/0").is_err());

        // Re-importing or re-registering an existing repo is refused.
        assert!(matches!(
            reg.import_snapshot(
                reg.new_entry("alpha", None, Vec::new()).unwrap(),
                "x",
                Snapshot::default()
            ),
            Err(RegistryError::AlreadyRegistered(_))
        ));
        drop((ha, hb));
        reg.unregister_repo("alpha").unwrap();
        assert!(matches!(
            reg.import_snapshot(
                reg.new_entry("alpha", None, Vec::new()).unwrap(),
                "x",
                Snapshot::default()
            ),
            Err(RegistryError::AlreadyImported(_))
        ));
        assert!(reg.get_entry("alpha").is_none());
        // Close every store before removing their files (Windows refuses to delete open files).
        drop(reg);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn registry_metadata_survives_restart() {
        let dir = test_dir("persistence");
        let adapters = vec![(
            "typescript".to_string(),
            vec!["node".to_string(), "dist/index.js".to_string()],
        )];
        let expected = {
            let reg = registry(&dir, 4);
            reg.register_repo(
                reg.new_entry("web", Some(dir.join("src/web")), adapters.clone())
                    .unwrap(),
            )
            .unwrap();
            register(&reg, "api");
            register(&reg, "gone");
            assert!(matches!(
                reg.register_repo(reg.new_entry("api", None, Vec::new()).unwrap()),
                Err(RegistryError::AlreadyRegistered(_))
            ));
            reg.unregister_repo("gone").unwrap();
            assert!(matches!(
                reg.unregister_repo("gone"),
                Err(RegistryError::NotFound(_))
            ));
            reg.list()
        };
        assert!(dir.join(REGISTRY_FILE).exists());
        assert_eq!(temp_files(&dir), Vec::<String>::new(), "no temp file left");

        let reopened = registry(&dir, 4);
        assert_eq!(reopened.list(), expected);
        let ids: Vec<String> = expected.iter().map(|e| e.repo_id.clone()).collect();
        assert_eq!(ids, ["api", "web"]);
        let web = reopened.get_entry("web").unwrap();
        assert_eq!(web.repo_root, Some(dir.join("src/web")));
        assert_eq!(web.adapters, adapters);
        assert_eq!(web.db_path, dir.join("web.sace.db"));
        reopened.open_or_get("web").unwrap();

        // The ephemeral registry never writes metadata.
        let ephemeral = RepoRegistry::default();
        register(&ephemeral, "scratch");
        let scratch = ephemeral.open_or_get("scratch").unwrap();
        assert!(scratch.entry().db_path.exists());
        assert!(!ephemeral.registry_path().exists());
        let ephemeral_dir = ephemeral.config().data_dir.clone();
        drop((scratch, ephemeral));
        fs::remove_dir_all(ephemeral_dir).unwrap();

        // Corrupt or tampered metadata fails loudly instead of silently dropping repos.
        fs::write(dir.join(REGISTRY_FILE), b"{not json").unwrap();
        assert!(matches!(
            RepoRegistry::open(RegistryConfig::new(&dir), Arc::new(SimClock::new(0))),
            Err(RegistryError::Metadata { .. })
        ));
        fs::write(
            dir.join(REGISTRY_FILE),
            br#"{"version":1,"repos":[{"repo_id":"../escape"}]}"#,
        )
        .unwrap();
        assert!(matches!(
            RepoRegistry::open(RegistryConfig::new(&dir), Arc::new(SimClock::new(0))),
            Err(RegistryError::Metadata { .. })
        ));
        drop(reopened);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn bounded_lru_evicts_only_idle_handles() {
        let dir = test_dir("lru");
        let reg = registry(&dir, 2);
        for id in ["r1", "r2"] {
            register(&reg, id);
        }
        reg.import_snapshot(
            reg.new_entry("r3", None, Vec::new()).unwrap(),
            "agent",
            Snapshot::default(),
        )
        .unwrap();
        assert!(reg.open_repo_ids().is_empty());
        drop(reg.open_or_get("r1").unwrap());
        let r2 = reg.open_or_get("r2").unwrap();
        assert_eq!(r2.events().publish(event("c1")), 1);
        drop(r2);
        drop(reg.open_or_get("r1").unwrap()); // r2 is now least recently used
        drop(reg.open_or_get("r3").unwrap());
        assert_eq!(reg.open_repo_ids(), ["r1", "r3"]);

        // r1 held by a caller, r3 has an open durable tx: neither may be evicted.
        let held = reg.open_or_get("r1").unwrap();
        let r3 = reg.open_or_get("r3").unwrap();
        let (_, base) = r3.store().head_snapshot("main").unwrap();
        let durable = r3
            .tx_store()
            .begin_tx_default("agent", &base.snapshot_id)
            .unwrap();
        drop(r3);
        assert!(matches!(
            reg.open_or_get("r2"),
            Err(RegistryError::Saturated { max_open: 2 })
        ));
        assert!(matches!(
            reg.unregister_repo("r3"),
            Err(RegistryError::Busy(_))
        ));
        assert!(matches!(
            reg.unregister_repo("r1"),
            Err(RegistryError::Busy(_))
        ));
        assert_eq!(reg.open_repo_ids(), ["r1", "r3"]);

        // An in-flight (request-scoped) tx also pins the handle.
        let r3 = reg.open_or_get("r3").unwrap();
        r3.tx_store().abort_tx(&durable.tx_id, "agent").unwrap();
        r3.tx_opened();
        drop(r3);
        assert!(matches!(
            reg.open_or_get("r2"),
            Err(RegistryError::Saturated { max_open: 2 })
        ));

        // Once r3's txs close it becomes the only idle victim.
        let r3 = reg.open_or_get("r3").unwrap();
        r3.tx_closed();
        r3.tx_closed(); // saturates at zero
        assert_eq!(r3.active_txs(), 0);
        drop(r3);
        let r2 = reg.open_or_get("r2").unwrap();
        assert_eq!(reg.open_repo_ids(), ["r1", "r2"]);
        assert_eq!(r2.repo_id(), "r2");
        // r2's event bus outlived its evicted handle: seq numbering continues.
        assert_eq!(r2.events().head_seq(), 1);
        assert_eq!(r2.events().publish(event("c2")), 2);
        assert!(Arc::ptr_eq(&held, &reg.open_or_get("r1").unwrap()));
        assert!(matches!(
            reg.open_or_get("missing"),
            Err(RegistryError::NotFound(_))
        ));
        drop((held, r2, reg));
        fs::remove_dir_all(&dir).unwrap();
    }
    #[test]
    fn live_reload_picks_up_out_of_process_registrations_without_wiping_state() {
        let dir = test_dir("reload");
        let hub = Arc::new(EventHub::new());
        let server = RepoRegistry::open_with_events(
            RegistryConfig::new(&dir),
            Arc::new(SimClock::new(0)),
            Arc::clone(&hub),
        )
        .unwrap();
        assert!(Arc::ptr_eq(server.event_hub(), &hub));
        register(&server, "live");
        let live = server.open_or_get("live").unwrap();
        assert!(
            Arc::ptr_eq(live.events(), &hub.bus("live")),
            "one shared hub"
        );
        drop(live);
        // Our own persist is not an external change.
        assert_eq!(server.reload_if_changed().unwrap(), None);

        // `sace-server repo register` from another process (a second registry on the dir).
        let cli = registry(&dir, 4);
        register(&cli, "fresh");
        // A repo-not-found miss reloads on demand: served on its very first request.
        let fresh = server.open_or_get("fresh").unwrap();
        assert_eq!(fresh.repo_id(), "fresh");
        drop(fresh);
        assert_eq!(server.reload_if_changed().unwrap(), None, "already applied");

        // Unregistered on disk while busy: deferred, never yanked from under its users.
        let busy = server.open_or_get("live").unwrap();
        cli.unregister_repo("live").unwrap();
        let report = server.reload_if_changed().unwrap().unwrap();
        assert_eq!(report.deferred, ["live"]);
        assert!(report.removed.is_empty());
        assert!(server.get_entry("live").is_some());
        drop(busy);
        let report = server.reload_from_disk().unwrap();
        assert_eq!(
            (report.removed.clone(), report.repo_count),
            (vec!["live".to_string()], 1)
        );
        assert!(server.open_repo_ids().iter().all(|id| id != "live"));

        // Corrupt metadata first seen by a repo miss is rejected AND recorded; the live
        // registry is kept.
        fs::write(dir.join(REGISTRY_FILE), b"{torn").unwrap();
        assert!(matches!(
            server.open_or_get("nope"),
            Err(RegistryError::NotFound(_))
        ));
        assert!(
            server.last_reload_error().is_some(),
            "miss-path rejection recorded"
        );
        assert_eq!(server.reload_if_changed().unwrap(), None, "logged once");
        fs::write(dir.join(REGISTRY_FILE), b"{torn again").unwrap();
        assert!(matches!(
            server.reload_if_changed(),
            Err(RegistryError::Metadata { .. })
        ));
        assert_eq!(server.list().len(), 1);
        assert!(server.open_or_get("fresh").is_ok());
        // The ephemeral registry never reloads.
        assert_eq!(RepoRegistry::new().reload_if_changed().unwrap(), None);
        drop((server, cli));
        fs::remove_dir_all(&dir).unwrap();
    }

    /// `(language, [python, passthrough_adapter.py, --language, language, (--mangle)])`.
    fn passthrough(language: &str, mangle: bool) -> AdapterSpec {
        let script =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/passthrough_adapter.py");
        let python = if cfg!(windows) { "python" } else { "python3" };
        let mut argv = vec![
            python.to_string(),
            script.display().to_string(),
            "--language".to_string(),
            language.to_string(),
        ];
        if mangle {
            argv.push("--mangle".to_string());
        }
        (language.to_string(), argv)
    }

    /// A registry whose repo `live` tracks `db/schema.sql` + `notes.txt` as opaque `text`.
    fn day0_repo(dir: &Path) -> RepoRegistry {
        let mut config = RegistryConfig::new(dir);
        config.compiler.max_workers = 1;
        let reg = RepoRegistry::open(config, Arc::new(SimClock::new(1_700_000_000_000))).unwrap();
        let files = vec![
            (
                "db/schema.sql".to_string(),
                promote::tests::SCHEMA.to_string(),
            ),
            ("notes.txt".to_string(), "keep me\n".to_string()),
        ];
        reg.import_snapshot(
            reg.new_entry("live", None, vec![passthrough("text", false)])
                .unwrap(),
            "seed",
            promote::tests::opaque_snapshot("text", &files),
        )
        .unwrap();
        reg
    }

    fn add(
        reg: &RepoRegistry,
        repo: &str,
        specs: &[&str],
    ) -> Result<AddAdaptersOutcome, PromotionError> {
        reg.add_adapters(
            repo,
            AddAdaptersRequest {
                adapters: promote::parse_adapter_specs(specs)?,
                promote: true,
                agent_id: "promoter".into(),
            },
        )
    }

    fn spec_string((language, argv): &AdapterSpec) -> String {
        format!("{language}={}", serde_json::to_string(argv).unwrap())
    }

    #[test]
    fn add_adapters_fails_closed_then_promotes_live_and_persists() {
        let dir = test_dir("add-adapters");
        let reg = day0_repo(&dir);
        let handle = reg.open_or_get("live").unwrap();
        let base = handle.store().get_ref("main").unwrap();
        let registry_before = fs::read(reg.registry_path()).unwrap();
        let journal = promote::journal_path(&dir, "live");

        assert!(matches!(
            add(&reg, "nope", &["sql=builtin"]),
            Err(PromotionError::RepoNotFound(_))
        ));
        let err = add(&reg, "live", &[&spec_string(&passthrough("text", false))]).unwrap_err();
        assert_eq!(err.http_status(), 409, "{err}");
        let err = add(&reg, "live", &["go=/nonexistent/sace-adapter-go"]).unwrap_err();
        let PromotionError::Failed { path, .. } = &err else {
            panic!("{err}")
        };
        assert_eq!(path, "adapter:go");
        let err = add(&reg, "live", &[&spec_string(&passthrough("sql", true))]).unwrap_err();
        let PromotionError::Failed { path, reason } = &err else {
            panic!("{err}")
        };
        assert_eq!(path, "db/schema.sql");
        assert!(reason.contains("byte-exact"), "{reason}");
        {
            let _busy = reg.reserve_promotion("live").unwrap();
            assert!(matches!(
                add(&reg, "live", &["sql=builtin"]),
                Err(PromotionError::InProgress(_))
            ));
        }
        // Every refusal left main, registry.json, the live router and the journal untouched.
        assert_eq!(handle.store().get_ref("main").unwrap(), base);
        assert_eq!(fs::read(reg.registry_path()).unwrap(), registry_before);
        assert_eq!(handle.adapter_specs(), vec![passthrough("text", false)]);
        assert_eq!(handle.adapter().language_for_path("db/schema.sql"), None);
        assert!(!journal.exists());

        let outcome = add(&reg, "live", &["sql=builtin"]).unwrap();
        assert_eq!(outcome.promoted_containers.len(), 1);
        assert_eq!(outcome.promoted_containers[0].path, "db/schema.sql");
        assert!(outcome.symbols_created >= 2);
        let commit_id = outcome.commit_id.clone().unwrap();
        assert_eq!(handle.store().get_ref("main").unwrap(), commit_id);
        // Hot-swapped in place: the SAME handle now routes `.sql` to the new adapter.
        assert!(Arc::ptr_eq(&handle, &reg.open_or_get("live").unwrap()));
        assert_eq!(
            handle
                .adapter()
                .language_for_path("db/schema.sql")
                .as_deref(),
            Some("sql")
        );
        assert_eq!(handle.entry().adapters, outcome.adapters);
        let (_, snap) = {
            let c = handle.store().get_commit(&commit_id).unwrap();
            let s = handle.store().get_snapshot(&c.snapshot_id).unwrap();
            (c, s)
        };
        let ctr = snap
            .containers
            .values()
            .find(|c| c.path_meta == "db/schema.sql")
            .unwrap();
        assert_eq!(ctr.language, "sql");
        let bytes = handle
            .adapter()
            .project_container(&snap, &ctr.container_id)
            .unwrap();
        assert_eq!(bytes.files["db/schema.sql"], promote::tests::SCHEMA);
        assert!(!journal.exists());
        assert!(
            handle.events().head_seq() >= 1,
            "promotion commit published"
        );
        // A second promotion of the same language is a 409; reopening keeps the adapter set.
        assert_eq!(
            add(&reg, "live", &["sql=builtin"])
                .unwrap_err()
                .http_status(),
            409
        );
        drop(handle);
        drop(reg);
        let reopened = day0_reopen(&dir);
        assert_eq!(
            reopened.get_entry("live").unwrap().adapters,
            outcome.adapters
        );
        drop(reopened);
        fs::remove_dir_all(&dir).unwrap();
    }

    fn day0_reopen(dir: &Path) -> RepoRegistry {
        let mut config = RegistryConfig::new(dir);
        config.compiler.max_workers = 1;
        RepoRegistry::open(config, Arc::new(SimClock::new(0))).unwrap()
    }

    #[test]
    fn crash_between_commit_and_registry_rolls_forward_or_discards() {
        let dir = test_dir("promotion-crash");
        let reg = day0_repo(&dir);
        let entry = reg.get_entry("live").unwrap();
        let journal_path = promote::journal_path(&dir, "live");
        let mut combined = entry.adapters.clone();
        combined.push(("sql".to_string(), vec!["builtin".to_string()]));
        // Land the promotion commit + journal, then "crash" before registry.json is updated.
        {
            let mut store = open_store(&entry, 4).unwrap();
            let commit = store.get_commit(&store.get_ref("main").unwrap()).unwrap();
            let snap = store.get_snapshot(&commit.snapshot_id).unwrap();
            let (routers, _) =
                spawn_live_routers(&combined, None, None, 1, &RepoLayout::default()).unwrap();
            let added = spawn_adapters_checked(&combined[1..], None, true).unwrap();
            let scratch = ScratchDir::create("live").unwrap();
            let plan = promote::plan_promotion(
                (commit, snap),
                routers.guard.as_ref(),
                added.as_ref(),
                &BTreeSet::from(["sql".to_string()]),
                scratch.path(),
            )
            .unwrap();
            promote::commit_promotion(&mut store, &plan, "p", "m", None, &mut |c| {
                let j = PromotionJournal {
                    version: promote::JOURNAL_FORMAT_VERSION,
                    repo_id: "live".into(),
                    adapters: combined.clone(),
                    commit_id: c.commit_id.clone(),
                    seq: c.seq,
                    pins: BTreeMap::new(),
                };
                write_atomic(&journal_path, &serde_json::to_vec(&j).unwrap())
                    .map_err(|e| PromotionError::Registry(e.to_string()))
            })
            .unwrap();
        }
        assert_eq!(reg.get_entry("live").unwrap().adapters, entry.adapters);
        drop(reg);
        // Restart: the landed commit is rolled forward into registry.json.
        let reg = day0_reopen(&dir);
        assert_eq!(reg.get_entry("live").unwrap().adapters, combined);
        assert!(!journal_path.exists());
        drop(reg);

        // A journal whose commit never landed is discarded: the adapter set stays.
        let ghost = PromotionJournal {
            version: promote::JOURNAL_FORMAT_VERSION,
            repo_id: "live".into(),
            adapters: vec![passthrough("text", false)],
            commit_id: "never-landed".into(),
            seq: 99,
            pins: BTreeMap::new(),
        };
        write_atomic(&journal_path, &serde_json::to_vec(&ghost).unwrap()).unwrap();
        let reg = day0_reopen(&dir);
        assert_eq!(reg.get_entry("live").unwrap().adapters, combined);
        assert!(!journal_path.exists());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = fs::metadata(reg.registry_path())
                .unwrap()
                .permissions()
                .mode();
            assert_eq!(mode & 0o777, 0o600, "registry.json is owner-only");
        }
        drop(reg);
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn out_of_process_add_adapter_hot_swaps_the_open_handle_on_reload() {
        let dir = test_dir("promotion-reload");
        let server = day0_repo(&dir);
        let live = server.open_or_get("live").unwrap();
        assert_eq!(live.adapter().language_for_path("db/schema.sql"), None);
        // `sace-server repo add-adapter` in another process (a second registry on the dir).
        let cli = day0_reopen(&dir);
        let outcome = add(&cli, "live", &["sql=builtin"]).unwrap();
        drop(cli);
        let report = server.reload_if_changed().unwrap().unwrap();
        assert_eq!(report.changed, ["live"]);
        assert_eq!(live.adapter_specs(), outcome.adapters);
        assert_eq!(
            live.adapter().language_for_path("db/schema.sql").as_deref(),
            Some("sql")
        );
        assert_eq!(
            live.store().get_ref("main").unwrap(),
            outcome.commit_id.unwrap()
        );
        drop((live, server));
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn reaper_snapshot_does_not_touch_lru_order() {
        let dir = test_dir("snapshot-lru");
        let reg = registry(&dir, 2);
        for id in ["a", "b", "c"] {
            register(&reg, id);
        }
        drop(reg.open_or_get("a").unwrap());
        drop(reg.open_or_get("b").unwrap()); // `a` is now least recently used
        // A background pass over every open handle must not make `a` look fresh.
        let snapshot = reg.open_repo_handles_snapshot();
        assert_eq!(snapshot.len(), 2);
        drop(snapshot);
        drop(reg.open_or_get("c").unwrap());
        assert_eq!(reg.open_repo_ids(), ["b", "c"], "`a` stayed the LRU victim");
        drop(reg);
        fs::remove_dir_all(&dir).unwrap();
    }

    /// `lang=program[,arg...]` split exactly as the `--adapter` CLI flag splits it.
    fn adapters(raw: &[&str]) -> Vec<(String, Vec<String>)> {
        raw.iter()
            .map(|r| {
                let (lang, cmd) = r.split_once('=').unwrap();
                (
                    lang.to_string(),
                    cmd.split(',').map(str::to_string).collect(),
                )
            })
            .collect()
    }

    #[test]
    fn text_builtin_is_a_fallback_and_its_absence_fails_closed() {
        let router = spawn_adapters(
            &adapters(&[
                "text=builtin:.toml,.sql,.lean",
                "config=builtin",
                "sql=builtin",
            ]),
            None,
        )
        .unwrap();
        assert_eq!(
            router.language_for_path("Cargo.toml").as_deref(),
            Some("config")
        );
        assert_eq!(router.language_for_path("db/1.sql").as_deref(), Some("sql"));
        assert_eq!(
            router.language_for_path("proofs/A.lean").as_deref(),
            Some("text")
        );
        assert_eq!(
            router.language_for_path("flake.nix"),
            None,
            "not in the list"
        );

        let without = spawn_adapters(&adapters(&["config=builtin"]), None).unwrap();
        for path in ["proofs/A.lean", "notes.txt", "flake.nix"] {
            assert_eq!(without.language_for_path(path), None, "{path}");
        }
        assert!(without.parse_symbol_in_language("text", "x\n").is_err());

        for bad in [
            &["text=builtin:"][..],
            &["text=builtin,.lean"][..],
            &["css=builtin:.scss"][..],
        ] {
            assert!(spawn_adapters(&adapters(bad), None).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn text_fallback_and_markdown_overlay_import_disjoint_files() {
        let dir = test_dir("text-fallback-import");
        fs::create_dir_all(dir.join("proofs")).unwrap();
        fs::write(dir.join("README.md"), "# Title\n\nBody.\n").unwrap();
        fs::write(dir.join("proofs/A.lean"), "theorem a : True := trivial\n").unwrap();
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"x\"\n").unwrap();
        fs::write(dir.join("notes.txt"), "plain\n").unwrap();
        // The text route also selects `.md`: the overlay keeps README.md, no duplicate path.
        let router = spawn_adapters(
            &adapters(&["markdown=builtin", "text=builtin:+.md,.lean,.toml"]),
            Some(&dir),
        )
        .unwrap();
        let snap = router.import_repo(&dir.to_string_lossy()).unwrap();
        let owners: BTreeMap<&str, &str> = snap
            .containers
            .values()
            .map(|c| (c.path_meta.as_str(), c.language.as_str()))
            .collect();
        assert_eq!(
            owners,
            BTreeMap::from([
                ("Cargo.toml", "text"),
                ("README.md", "markdown"),
                ("notes.txt", "text"),
                ("proofs/A.lean", "text"),
            ])
        );
        drop(router);
        fs::remove_dir_all(&dir).unwrap();
    }
}

fn register_sfc(router: &mut RouterAdapter, configured: &[AdapterSpec], repo_root: Option<&Path>) {
    use sace_adapter_sfc::{SfcAdapter, SfcDialect};

    for dialect in [SfcDialect::Vue, SfcDialect::Svelte, SfcDialect::Astro] {
        let language = dialect.language();
        if configured.iter().any(|(explicit, _)| explicit == language) {
            continue;
        }
        let mut adapter = SfcAdapter::new().with_dialect(dialect);
        if let Some(root) = repo_root {
            adapter = adapter.with_repo_root(root.to_path_buf());
        }
        router.register(language, Box::new(adapter));
    }
}

#[cfg(test)]
mod python_route_tests {
    use super::{RegistryError, parse_adapter_specs, probe_adapters};

    #[test]
    fn python_builtin_routes_in_process() -> Result<(), RegistryError> {
        let adapters = parse_adapter_specs(&["python=builtin"])?;
        probe_adapters(&adapters, None)
    }

    #[test]
    fn explicit_python_stdio_command_takes_precedence() -> Result<(), RegistryError> {
        let adapters = parse_adapter_specs(&["python=sace-test-nonexistent-python-sidecar"])?;
        let result = probe_adapters(&adapters, None);
        assert!(
            matches!(result, Err(RegistryError::Adapter(message)) if message.contains("failed to spawn"))
        );
        Ok(())
    }
}

/// #248 / #200: detection, `<lang>=builtin` validation (registration and live promotion) and
/// registry wiring all read the ONE `sace_mcp::adapter_catalog`, so they cannot drift.
#[cfg(test)]
mod catalog_consistency_tests {
    use super::{
        BUILTIN_ADAPTER, RegistryError, adapter_catalog, parse_adapter_spec, spawn_adapters,
        spawn_live_routers,
    };
    use crate::repo_layout::RepoLayout;
    use sace_engine::{LanguageAdapter, SoundnessMode};
    use std::collections::BTreeSet;

    #[test]
    fn catalog_languages_and_detection_extensions_are_unique() {
        let mut languages = BTreeSet::new();
        let mut extensions = BTreeSet::new();
        for spec in adapter_catalog::CATALOG {
            assert!(languages.insert(spec.language), "{} twice", spec.language);
            for ext in spec.extensions {
                assert!(extensions.insert(*ext), "extension `{ext}` claimed twice");
                assert!(!ext.starts_with('.'), "{ext}");
            }
            match spec.detection {
                adapter_catalog::Detection::Always => {
                    assert!(spec.builtin.is_some(), "{}", spec.language);
                }
                adapter_catalog::Detection::OnExtensions => {
                    assert!(!spec.extensions.is_empty(), "{}", spec.language);
                    assert!(
                        spec.builtin.is_some() || spec.sidecar.is_some(),
                        "{} is detected but has nothing to register",
                        spec.language
                    );
                }
                adapter_catalog::Detection::Explicit => {
                    assert!(spec.extensions.is_empty(), "{}", spec.language);
                }
            }
        }
    }

    #[test]
    fn every_catalog_builtin_is_accepted_by_promotion_and_spawned_by_the_registry() {
        let builtins: Vec<&str> = adapter_catalog::builtin_languages().collect();
        assert_eq!(
            builtins.iter().copied().collect::<BTreeSet<_>>(),
            BTreeSet::from([
                "markdown",
                "css",
                "html",
                "config",
                "sql",
                "hcl",
                "sfc",
                "python",
                "typescript",
                "rust",
            ]),
        );
        for language in builtins {
            let raw = format!("{language}={BUILTIN_ADAPTER}");
            let registered = parse_adapter_spec(&raw).unwrap();
            let promoted = crate::promote::parse_adapter_spec(&raw).unwrap();
            assert_eq!(registered, promoted, "{language}");
            assert!(
                spawn_adapters(&[promoted], None).is_ok(),
                "registry cannot wire catalog builtin `{language}`"
            );
        }
    }

    #[test]
    fn non_builtin_languages_are_refused_with_the_catalog_list() {
        let supported = adapter_catalog::builtin_languages_list();
        for language in ["lean", "quint", "go", "lua"] {
            let raw = format!("{language}={BUILTIN_ADAPTER}");
            let err = crate::promote::parse_adapter_spec(&raw).unwrap_err();
            assert!(err.to_string().contains(&supported), "{err}");
            let spec = (language.to_owned(), vec![BUILTIN_ADAPTER.to_owned()]);
            match spawn_adapters(&[spec], None).err() {
                Some(RegistryError::Adapter(message)) => {
                    assert!(message.contains(&supported), "{message}");
                }
                other => panic!("`{language}=builtin` must be refused, got {other:?}"),
            }
        }
    }

    /// Lightweight (shared) sidecars and their soundness come from the catalog: a shared
    /// language keeps ONE process for guard + fast lane + workers' slots, an unshared one gets
    /// a process per slot.
    #[test]
    fn sidecar_sharing_and_soundness_follow_the_catalog() {
        let missing = "sace-test-nonexistent-sidecar".to_owned();
        let specs: Vec<(String, Vec<String>)> = ["php", "rust", "go", "lean"]
            .iter()
            .map(|language| ((*language).to_owned(), vec![missing.clone()]))
            .collect();
        let (_routers, workers) =
            spawn_live_routers(&specs, None, None, 3, &RepoLayout::default()).unwrap();
        for (language, slots) in &workers {
            let expected = if adapter_catalog::shared_across_workers(language) {
                2 // guard + fast lane; workers reuse the guard
            } else {
                5 // guard + fast lane + 3 workers
            };
            assert_eq!(slots.len(), expected, "{language}");
            for slot in slots {
                assert_eq!(
                    slot.soundness_mode(),
                    adapter_catalog::soundness(language),
                    "{language}"
                );
            }
        }
        assert_eq!(
            adapter_catalog::soundness("php"),
            SoundnessMode::DynamicPartial
        );
        assert_eq!(
            adapter_catalog::soundness("rust"),
            SoundnessMode::StaticSound
        );
        assert_eq!(
            adapter_catalog::soundness("unknown-lang"),
            SoundnessMode::StaticSound
        );
        assert!(adapter_catalog::auxiliary_files("rust").contains(&"Cargo.toml"));
        assert!(adapter_catalog::auxiliary_files("go").is_empty());
    }
}
