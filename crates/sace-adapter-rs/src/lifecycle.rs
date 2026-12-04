//! Process lifecycle: the sidecar must never outlive its parent.
//!
//! A watchdog thread polls the parent pid. When the parent dies (the sidecar is reparented to
//! init or a subreaper), nobody can ever read a reply, so the watchdog SIGKILLs every descendant
//! process (`cargo`, `rustc`, `rust-analyzer`, …) and exits at once — even in the middle of a long
//! `import_repo` or validation that is not reading stdin.
//!
//! Children deliberately stay in the adapter's process group, so a signal to the whole group
//! (Ctrl-C on a foreground `sace-mcp`, a supervisor killing the group) still reaches them.
//!
//! A clean stdin EOF is NOT a reason to abort: `echo '{…}' | sace-adapter-rs` closes stdin before
//! the reply is written, and the caller is still waiting for it. `main` drains queued requests and
//! returns normally (so destructors run) after EOF.

use std::collections::{BTreeMap, BTreeSet};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};

/// How often the watchdog checks the parent. On Windows every check spawns `tasklist`, so it
/// runs once a second instead of ten times.
pub(crate) const WATCHDOG_PERIOD: std::time::Duration = if cfg!(windows) {
    std::time::Duration::from_secs(1)
} else {
    std::time::Duration::from_millis(100)
};

/// Every descendant of `root` in a `(pid, ppid)` table, parents before children.
pub(crate) fn descendants(root: u32, table: &[(u32, u32)]) -> Vec<u32> {
    let mut kids: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for (pid, ppid) in table {
        kids.entry(*ppid).or_default().push(*pid);
    }
    let mut seen: BTreeSet<u32> = BTreeSet::new();
    let mut out = Vec::new();
    let mut queue = std::collections::VecDeque::from([root]);
    while let Some(p) = queue.pop_front() {
        for c in kids.get(&p).into_iter().flatten() {
            if *c != root && seen.insert(*c) {
                out.push(*c);
                queue.push_back(*c);
            }
        }
    }
    out
}

/// Kill every descendant of this process, parents first so nothing respawns: `kill -KILL` on
/// unix, `taskkill /F /T` on Windows. The process lister itself is never targeted.
pub(crate) fn kill_descendants() {
    let Some((rows, lister)) = process_table() else {
        return;
    };
    let pids: Vec<u32> = live_descendants(std::process::id(), &rows)
        .into_iter()
        .filter(|pid| *pid != lister && *pid != 0)
        .collect();
    if pids.is_empty() {
        return;
    }
    let mut cmd = if cfg!(windows) {
        let mut taskkill = sace_host::command("taskkill");
        taskkill.args(taskkill_args(&pids));
        taskkill
    } else {
        let mut kill = sace_host::command("kill");
        kill.arg("-KILL").args(pids.iter().map(u32::to_string));
        kill
    };
    let _ = quiet(&mut cmd).stdout(Stdio::null()).status();
}

/// Start the watchdog: exits when the parent dies, or when the parent stays alive but has
/// closed both pipes in the middle of a request ([`stdout_reader_gone`]).
///
/// On unix the parent is gone once this process is reparented. Windows never reparents and the
/// standard library has no parent-pid call, so the parent is looked up once in the process table
/// ([`windows_parent`]) and then polled with `tasklist` ([`parse_tasklist_pid_alive`]), matching
/// its image name too so a recycled pid does not keep the adapter alive. When the parent cannot
/// be identified only the pipe check runs.
pub(crate) fn start_watchdog() {
    if !(cfg!(unix) || cfg!(windows)) {
        return;
    }
    #[cfg(unix)]
    let unix_parent = Some(std::os::unix::process::parent_id());
    #[cfg(not(unix))]
    let unix_parent: Option<u32> = None;
    let spawned = std::thread::Builder::new()
        .name("sace-parent-watchdog".into())
        .spawn(move || {
            let (parent, image) = guarded_parent(unix_parent);
            let mut watch = ParentWatch::new(PARENT_GONE_AFTER);
            let mut ticks = 0u32;
            loop {
                std::thread::sleep(WATCHDOG_PERIOD);
                ticks = ticks.wrapping_add(1);
                let alive = parent.and_then(|pid| parent_alive(pid, image.as_deref()));
                let probe_due = ticks.is_multiple_of(PROBE_EVERY_TICKS);
                if let Some(reason) =
                    watchdog_step(&mut watch, parent, alive, probe_due, stdout_reader_gone)
                {
                    abandon(&reason);
                }
            }
        });
    if let Err(e) = spawned {
        eprintln!("[sace-adapter-rs] cannot start the parent watchdog: {e}");
    }
}

/// Watchdog ticks between two stdout probes ([`stdout_reader_gone`]): about once a second.
pub(crate) const PROBE_EVERY_TICKS: u32 = if cfg!(windows) { 1 } else { 10 };

/// Set by the stdin reader at EOF.
static STDIN_CLOSED: AtomicBool = AtomicBool::new(false);

/// A request is being handled and its reply not yet written.
static BUSY: AtomicBool = AtomicBool::new(false);

/// The stdin reader saw EOF: a running request may now be the last one anybody reads.
pub(crate) fn note_stdin_closed() {
    STDIN_CLOSED.store(true, Ordering::SeqCst);
}

/// `true` before a request is handled; `false` with the stdout lock HELD, right before its
/// reply is written, so a probe never lands after the last reply line.
pub(crate) fn set_busy(busy: bool) {
    BUSY.store(busy, Ordering::SeqCst);
}

/// Probe whether anybody still reads `out`, with no `unsafe` and no new dependency: write ONE
/// space (JSON whitespace, so it only ever prefixes the reply line still being produced) and
/// flush. Rust ignores `SIGPIPE`, so a pipe whose read end is closed reports `BrokenPipe` (on
/// Windows `ERROR_NO_DATA`, which std also maps to `BrokenPipe`).
pub(crate) fn probe(out: &mut impl std::io::Write) -> std::io::Result<()> {
    out.write_all(b" ")?;
    out.flush()
}

/// Closed-pipe detection while the parent stays alive: once stdin is at EOF and a request is
/// running, probe stdout ([`probe`]) under its lock. `true` when nobody can read the reply.
/// With stdin open, or between requests, stdout is never touched, so normal replies and
/// one-shot `echo '{…}' | sace-adapter-rs` output are unchanged (bar leading spaces on a
/// slow reply).
fn stdout_reader_gone() -> bool {
    if !STDIN_CLOSED.load(Ordering::SeqCst) || !BUSY.load(Ordering::SeqCst) {
        return false;
    }
    let mut out = std::io::stdout().lock();
    BUSY.load(Ordering::SeqCst) && probe(&mut out).is_err()
}

/// Nobody can ever read a reply: kill every descendant and exit at once.
pub(crate) fn abandon(reason: &str) -> ! {
    eprintln!("[sace-adapter-rs] {reason}; killing children and exiting");
    kill_descendants();
    std::process::exit(0)
}

/// Consecutive "parent is gone" polls before the watchdog gives up. Unix reparenting is
/// definitive; a Windows `tasklist` answer is confirmed once more.
pub(crate) const PARENT_GONE_AFTER: u32 = if cfg!(windows) { 2 } else { 1 };

/// One row of the process table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ProcessRow {
    pub pid: u32,
    pub ppid: u32,
    /// Creation time (Windows FILETIME); `0` when unknown, as on unix.
    pub created: u64,
}

/// Parse `pid ppid [created]` lines: `ps -axo pid=,ppid=` on unix, the `powershell` CIM dump of
/// [`process_table`] on Windows. Lines that do not start with two numbers are skipped.
pub(crate) fn parse_process_table(text: &str) -> Vec<ProcessRow> {
    text.lines()
        .filter_map(|line| {
            let mut it = line.split_whitespace();
            let pid = it.next()?.parse().ok()?;
            let parent = it.next()?.parse().ok()?;
            let created = it.next().and_then(|c| c.parse().ok()).unwrap_or(0);
            Some(ProcessRow {
                pid,
                ppid: parent,
                created,
            })
        })
        .collect()
}

/// [`descendants`] of `root`, ignoring any parent link where the child was created BEFORE its
/// parent: Windows keeps a dead parent's pid in `ParentProcessId`, so once that pid is reused an
/// unrelated, older process would otherwise look like our child.
pub(crate) fn live_descendants(root: u32, rows: &[ProcessRow]) -> Vec<u32> {
    let created: BTreeMap<u32, u64> = rows.iter().map(|r| (r.pid, r.created)).collect();
    let table: Vec<(u32, u32)> = rows
        .iter()
        .filter(|r| {
            let parent = created.get(&r.ppid).copied().unwrap_or(0);
            r.created == 0 || parent == 0 || r.created >= parent
        })
        .map(|r| (r.pid, r.ppid))
        .collect();
    descendants(root, &table)
}

/// The process table and the pid of the lister that produced it (it shows up as our child).
fn process_table() -> Option<(Vec<ProcessRow>, u32)> {
    let mut cmd = if cfg!(windows) {
        let mut ps = sace_host::command("powershell");
        ps.args([
            "-NoProfile",
            "-NonInteractive",
            "-Command",
            WINDOWS_PROCESS_QUERY,
        ]);
        ps
    } else {
        let mut ps = sace_host::command("ps");
        ps.args(["-axo", "pid=,ppid="]);
        ps
    };
    let child = quiet(&mut cmd).stdout(Stdio::piped()).spawn().ok()?;
    let lister = child.id();
    let out = child.wait_with_output().ok()?;
    Some((
        parse_process_table(&String::from_utf8_lossy(&out.stdout)),
        lister,
    ))
}

/// `pid ppid created` for every Windows process (`created` as FILETIME, `0` when unknown).
/// Single quotes only, so the command line needs no escaping.
pub(crate) const WINDOWS_PROCESS_QUERY: &str = concat!(
    "Get-CimInstance Win32_Process | ForEach-Object { '{0} {1} {2}' -f $_.ProcessId, ",
    "$_.ParentProcessId, $(if ($_.CreationDate) { $_.CreationDate.ToFileTimeUtc() } else { 0 }) }",
);

/// Null stdin and stderr; on Windows also no console window flashing up for the helper.
fn quiet(cmd: &mut Command) -> &mut Command {
    cmd.stdin(Stdio::null()).stderr(Stdio::null());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        /// `CREATE_NO_WINDOW` process creation flag.
        const CREATE_NO_WINDOW: u32 = 0x0800_0000;
        cmd.creation_flags(CREATE_NO_WINDOW);
    }
    cmd
}

/// `taskkill` arguments that force-kill each pid together with its whole tree.
pub(crate) fn taskkill_args(pids: &[u32]) -> Vec<String> {
    let mut args = vec!["/F".to_string(), "/T".to_string()];
    for pid in pids {
        args.push("/PID".to_string());
        args.push(pid.to_string());
    }
    args
}

/// The live parent of `own` in a process table, or `None` when it cannot be trusted: no row for
/// `own`, no parent pid, the parent already exited, or its pid now belongs to a process created
/// after `own` (Windows does not reparent, so `ParentProcessId` can name a recycled pid).
pub(crate) fn windows_parent(own: u32, rows: &[ProcessRow]) -> Option<u32> {
    let me = rows.iter().find(|r| r.pid == own)?;
    if me.ppid == 0 || me.ppid == own {
        return None;
    }
    let parent = rows.iter().find(|r| r.pid == me.ppid)?;
    let recycled = me.created != 0 && parent.created > me.created;
    (!recycled).then_some(me.ppid)
}

/// Split one CSV line into fields; quoted fields may hold commas and `""` escapes.
pub(crate) fn csv_fields(line: &str) -> Vec<String> {
    let mut fields = Vec::new();
    let mut field = String::new();
    let mut quoted = false;
    let mut chars = line.trim_end().chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '"' if quoted && chars.peek() == Some(&'"') => {
                field.push('"');
                chars.next();
            }
            '"' => quoted = !quoted,
            ',' if !quoted => fields.push(std::mem::take(&mut field)),
            _ => field.push(c),
        }
    }
    fields.push(field);
    fields
}

/// `(image name, pid)` of every `tasklist /FO CSV /NH` row. `INFO:` lines (no match, in the
/// system language) and anything else not starting with a quote are skipped.
fn tasklist_rows(csv: &str) -> Vec<(String, u32)> {
    csv.lines()
        .filter(|l| l.starts_with('"'))
        .filter_map(|l| {
            let mut fields = csv_fields(l).into_iter();
            let image = fields.next()?;
            let pid = fields.next()?.trim().parse().ok()?;
            Some((image, pid))
        })
        .collect()
}

/// Is `pid` (with image name `image`, when known) alive per `tasklist /FI "PID eq <pid>" /FO CSV
/// /NH` output? The pid must match a whole field, so pid `1` never matches `12`. `None` when
/// the output is empty (the check itself failed, so nothing can be concluded).
pub(crate) fn parse_tasklist_pid_alive(csv: &str, pid: u32, image: Option<&str>) -> Option<bool> {
    if csv.trim().is_empty() {
        return None;
    }
    Some(tasklist_rows(csv).iter().any(|(name, row_pid)| {
        *row_pid == pid && image.is_none_or(|want| name.eq_ignore_ascii_case(want))
    }))
}

/// The image name `tasklist` reports for exactly `pid`.
pub(crate) fn parse_tasklist_image(csv: &str, pid: u32) -> Option<String> {
    tasklist_rows(csv)
        .into_iter()
        .find_map(|(name, row_pid)| (row_pid == pid).then_some(name))
}

/// `tasklist` output (stdout then stderr) for exactly one pid, or `None` when it could not run.
/// Both streams are read because the "no tasks" notice goes to stderr on some Windows builds:
/// with stderr dropped, a dead parent would look like an empty, inconclusive answer forever.
fn tasklist(pid: u32) -> Option<String> {
    let mut cmd = sace_host::command("tasklist");
    cmd.args(["/FI", &format!("PID eq {pid}"), "/FO", "CSV", "/NH"]);
    let out = quiet(&mut cmd).stderr(Stdio::piped()).output().ok()?;
    if !out.status.success() {
        return None;
    }
    let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
    text.push_str(&String::from_utf8_lossy(&out.stderr));
    Some(text)
}

/// The image name of `pid`, from `tasklist`.
fn tasklist_image(pid: u32) -> Option<String> {
    parse_tasklist_image(&tasklist(pid)?, pid)
}

/// The parent the watchdog guards and, on Windows, its image name. Unix already knows the
/// parent; elsewhere it is looked up in the process table.
fn guarded_parent(unix_parent: Option<u32>) -> (Option<u32>, Option<String>) {
    if unix_parent.is_some() {
        return (unix_parent, None);
    }
    let parent = process_table().and_then(|(rows, _)| windows_parent(std::process::id(), &rows));
    if parent.is_none() {
        eprintln!("[sace-adapter-rs] parent process unknown; only closed pipes stop the adapter");
    }
    (parent, parent.and_then(tasklist_image))
}

/// Is the parent `pid` still alive? `None` when that cannot be told this time.
fn parent_alive(pid: u32, image: Option<&str>) -> Option<bool> {
    #[cfg(unix)]
    let unix_parent = Some(std::os::unix::process::parent_id());
    #[cfg(not(unix))]
    let unix_parent: Option<u32> = None;
    if let Some(current) = unix_parent {
        return Some(current == pid);
    }
    parse_tasklist_pid_alive(&tasklist(pid)?, pid, image)
}

/// Debounces parent-liveness polls: the parent counts as gone only after `threshold`
/// consecutive "gone" answers. An "unknown" answer (the check failed) resets the count.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ParentWatch {
    misses: u32,
    threshold: u32,
}

impl ParentWatch {
    pub(crate) const fn new(threshold: u32) -> Self {
        Self {
            misses: 0,
            threshold,
        }
    }

    /// Feed one poll (`Some(true)` alive, `Some(false)` gone, `None` unknown); `true` once the
    /// parent is confirmed gone.
    pub(crate) fn observe(&mut self, alive: Option<bool>) -> bool {
        if alive == Some(false) {
            self.misses = self.misses.saturating_add(1);
        } else {
            self.misses = 0;
        }
        self.misses >= self.threshold.max(1)
    }
}

/// One watchdog tick, without side effects: the reason to abandon, if any. `reader_gone` is
/// only called when a stdout probe is due.
pub(crate) fn watchdog_step(
    watch: &mut ParentWatch,
    parent: Option<u32>,
    alive: Option<bool>,
    probe_due: bool,
    reader_gone: impl FnOnce() -> bool,
) -> Option<String> {
    if watch.observe(alive) {
        let pid = parent.map_or_else(|| "?".to_string(), |p| p.to_string());
        return Some(format!("parent process {pid} is gone"));
    }
    (probe_due && reader_gone())
        .then(|| "stdin is at EOF and stdout is closed while a request runs".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn descendants_are_parents_first_and_exclude_unrelated_processes() {
        let table = [
            (1, 0),
            (10, 1),
            (20, 10),
            (21, 10),
            (30, 20),
            (40, 1),
            (50, 40),
        ];
        assert_eq!(descendants(10, &table), vec![20, 21, 30]);
        assert_eq!(descendants(30, &table), Vec::<u32>::new());
    }

    #[test]
    fn process_table_parses_ps_and_windows_cim_lines() {
        let ps = "    1     0\n  412     1\nPID PPID\n\n 9000   412\n";
        assert_eq!(
            parse_process_table(ps),
            vec![
                ProcessRow {
                    pid: 1,
                    ppid: 0,
                    created: 0
                },
                ProcessRow {
                    pid: 412,
                    ppid: 1,
                    created: 0
                },
                ProcessRow {
                    pid: 9000,
                    ppid: 412,
                    created: 0
                },
            ]
        );
        let cim = "0 0 0\r\n4 0 0\r\n4242 812 133700000000000000\r\nGet-CimInstance : boom\r\n";
        assert_eq!(
            parse_process_table(cim),
            vec![
                ProcessRow {
                    pid: 0,
                    ppid: 0,
                    created: 0
                },
                ProcessRow {
                    pid: 4,
                    ppid: 0,
                    created: 0
                },
                ProcessRow {
                    pid: 4242,
                    ppid: 812,
                    created: 133_700_000_000_000_000
                },
            ]
        );
    }

    #[test]
    fn windows_descendant_tree_skips_older_processes_with_a_recycled_parent_pid() {
        let row = |pid, ppid, created| ProcessRow { pid, ppid, created };
        let rows = [
            row(4, 0, 0),
            row(100, 4, 10),   // sace-mcp
            row(200, 100, 20), // the adapter (root)
            row(300, 200, 30), // cargo
            row(301, 300, 31), // rustc
            row(310, 200, 32), // rust-analyzer
            row(320, 200, 0),  // creation time unknown: kept
            row(150, 300, 15), // older than cargo: its real parent died, pid 300 was reused
            row(151, 150, 16), // ... and its own child
            row(400, 100, 40), // a sibling of the adapter
        ];
        assert_eq!(live_descendants(200, &rows), vec![300, 310, 320, 301]);
        assert_eq!(live_descendants(301, &rows), Vec::<u32>::new());
    }

    #[test]
    fn taskkill_kills_every_tree_by_force() {
        assert_eq!(
            taskkill_args(&[300, 310]),
            ["/F", "/T", "/PID", "300", "/PID", "310"]
        );
    }

    #[test]
    fn windows_parent_is_trusted_only_when_it_is_older_than_us() {
        let row = |pid, ppid, created| ProcessRow { pid, ppid, created };
        let rows = [row(100, 4, 10), row(200, 100, 20)];
        assert_eq!(windows_parent(200, &rows), Some(100));
        // Our row is missing: unknown.
        assert_eq!(windows_parent(999, &rows), None);
        // The parent already exited.
        assert_eq!(windows_parent(200, &[row(200, 100, 20)]), None);
        // Pid 100 was recycled by a process newer than us.
        assert_eq!(
            windows_parent(200, &[row(100, 4, 50), row(200, 100, 20)]),
            None
        );
        // No parent at all.
        assert_eq!(windows_parent(200, &[row(200, 0, 20)]), None);
        // Unknown creation times: trusted.
        assert_eq!(
            windows_parent(200, &[row(100, 4, 0), row(200, 100, 0)]),
            Some(100)
        );
    }

    #[test]
    fn csv_fields_handle_quotes_commas_and_escapes() {
        assert_eq!(
            csv_fields("\"sace-mcp.exe\",\"12\",\"Console\",\"1\",\"17,896 K\"\r"),
            ["sace-mcp.exe", "12", "Console", "1", "17,896 K"]
        );
        assert_eq!(csv_fields("\"a \"\"b\"\"\",c"), ["a \"b\"", "c"]);
        assert_eq!(csv_fields(""), [""]);
    }

    #[test]
    fn tasklist_pid_must_match_exactly() {
        let twelve = "\"sace-mcp.exe\",\"12\",\"Console\",\"1\",\"17,896 K\"\r\n";
        assert_eq!(parse_tasklist_pid_alive(twelve, 12, None), Some(true));
        assert_eq!(parse_tasklist_pid_alive(twelve, 1, None), Some(false));
        assert_eq!(parse_tasklist_pid_alive(twelve, 2, None), Some(false));
        assert_eq!(parse_tasklist_pid_alive(twelve, 123, None), Some(false));
        let one = "\"System\",\"1\",\"Services\",\"0\",\"8 K\"\r\n";
        assert_eq!(parse_tasklist_pid_alive(one, 1, None), Some(true));
        assert_eq!(parse_tasklist_pid_alive(one, 12, None), Some(false));
    }

    #[test]
    fn tasklist_no_match_info_line_means_gone_and_empty_output_means_unknown() {
        let info = "INFO: No tasks are running which match the specified criteria.\r\n";
        assert_eq!(parse_tasklist_pid_alive(info, 12, None), Some(false));
        // Localised message: still no CSV row.
        let localised =
            "INFORMATION: Es werden keine Aufgaben mit den angegebenen Kriterien ausgeführt.\r\n";
        assert_eq!(parse_tasklist_pid_alive(localised, 12, None), Some(false));
        assert_eq!(parse_tasklist_pid_alive("", 12, None), None);
        assert_eq!(parse_tasklist_pid_alive("  \r\n", 12, None), None);
        assert_eq!(parse_tasklist_image(info, 12), None);
    }

    #[test]
    fn tasklist_image_name_guards_against_a_recycled_parent_pid() {
        let row = "\"sace-mcp.exe\",\"812\",\"Console\",\"1\",\"17,896 K\"\r\n";
        assert_eq!(
            parse_tasklist_image(row, 812).as_deref(),
            Some("sace-mcp.exe")
        );
        assert_eq!(parse_tasklist_image(row, 81), None);
        assert_eq!(
            parse_tasklist_pid_alive(row, 812, Some("SACE-MCP.EXE")),
            Some(true)
        );
        let reused = "\"notepad.exe\",\"812\",\"Console\",\"1\",\"9,000 K\"\r\n";
        assert_eq!(
            parse_tasklist_pid_alive(reused, 812, Some("sace-mcp.exe")),
            Some(false)
        );
    }

    #[test]
    fn parent_watch_needs_consecutive_gone_polls_and_unknown_resets() {
        let mut watch = ParentWatch::new(2);
        assert!(!watch.observe(Some(false)));
        assert!(!watch.observe(None), "a failed check is not a death");
        assert!(!watch.observe(Some(false)));
        assert!(!watch.observe(Some(true)));
        assert!(!watch.observe(Some(false)));
        assert!(watch.observe(Some(false)));
        let mut unix = ParentWatch::new(PARENT_GONE_AFTER);
        assert!(!unix.observe(Some(true)));
        assert_eq!(unix.observe(Some(false)), PARENT_GONE_AFTER == 1);
        let mut zero = ParentWatch::new(0);
        assert!(
            !zero.observe(Some(true)),
            "a zero threshold still needs one gone poll"
        );
        assert!(zero.observe(Some(false)));
    }

    #[test]
    fn watchdog_step_signals_parent_death_and_closed_pipes() {
        let never = || -> bool { panic!("stdout must not be probed") };
        let mut watch = ParentWatch::new(1);
        assert_eq!(
            watchdog_step(&mut watch, Some(812), Some(true), false, never),
            None
        );
        assert_eq!(watchdog_step(&mut watch, None, None, false, never), None);
        assert_eq!(
            watchdog_step(&mut watch, Some(812), Some(false), true, never).as_deref(),
            Some("parent process 812 is gone")
        );
        let mut watch = ParentWatch::new(1);
        assert_eq!(
            watchdog_step(&mut watch, Some(812), Some(true), true, || false),
            None
        );
        assert_eq!(
            watchdog_step(&mut watch, None, None, true, || true).as_deref(),
            Some("stdin is at EOF and stdout is closed while a request runs")
        );
    }

    #[test]
    fn windows_process_query_needs_no_command_line_escaping() {
        assert!(!WINDOWS_PROCESS_QUERY.contains('"'));
        assert!(WINDOWS_PROCESS_QUERY.contains("ParentProcessId"));
    }

    #[test]
    fn probe_reports_a_closed_reader_and_writes_only_json_whitespace() {
        use std::io::Read;
        let (mut reader, mut writer) = std::io::pipe().unwrap();
        probe(&mut writer).unwrap();
        let mut buf = [0u8; 1];
        reader.read_exact(&mut buf).unwrap();
        assert_eq!(&buf, b" ");
        let reply: serde_json::Value = serde_json::from_str("  {\"id\": 1}").unwrap();
        assert_eq!(reply["id"], 1, "a probed reply line still parses");
        drop(reader);
        // A parallel test's fork can hold a copy of the read end until its `exec`: retry briefly.
        let broken = (0..100).find_map(|_| {
            if let Err(e) = probe(&mut writer) {
                Some(e.kind())
            } else {
                std::thread::sleep(std::time::Duration::from_millis(10));
                None
            }
        });
        assert_eq!(broken, Some(std::io::ErrorKind::BrokenPipe));
    }

    #[test]
    fn stdout_is_only_probed_after_stdin_eof_during_a_request() {
        // Neither flag set in this test process: the watchdog never writes to stdout.
        assert!(!STDIN_CLOSED.load(Ordering::SeqCst));
        assert!(!stdout_reader_gone());
    }
}
