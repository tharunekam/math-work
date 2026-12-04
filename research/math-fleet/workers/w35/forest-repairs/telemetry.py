"""Owned-process telemetry and compiler resource bounds for diagnostics.

The canonical invoke function is not edited. Its scoped subprocess proxy records
the exact Popen PID/session and adds resource-only compiler options. No
preexec_fn runs in a forked multithreaded Python process.
"""
import json
import os
from pathlib import Path
import signal
import subprocess
import threading
import time


RESOURCE_POLICY = {
    "version": 2,
    "compile_timeout_seconds": 1800,
    "lean_memory_mb": 10240,
    "lean_threads": 1,
    "RLIMIT_AS": None,
    "RLIMIT_DATA": None,
    "virtual_limit_omission_reason": "Pinned Lean rejects valid small kernel proofs under4GiB and8GiB AS caps; virtual reservations exceed resident use. Lean-M2048-j1 control passes.",
    "aggregate_private_memory_ceiling_bytes": 3 * 1024**3,
    "private_memory_capacity_fraction": 0.55,
    "private_memory_available_fraction": 0.70,
    "owned_budget_metric": "sum(RssAnon + RssShmem + max(VmSwap, smaps_rollup.Swap)) including driver",
    "file_backed_rss": "recorded in full but excluded from the private-memory budget",
    "missing_memory_data": "fail closed for a still-live owned process or driver",
    "host_available_floor_bytes": 2 * 1024**3,
    "host_available_reserve_fraction": 0.10,
    "finite_cgroup_headroom_floor_bytes": 128 * 1024**2,
    "finite_cgroup_headroom_ceiling_bytes": 512 * 1024**2,
    "finite_cgroup_reserve_fraction": 0.10,
    "sample_seconds": 0.2,
    "termination_grace_seconds": 2,
    "process_tracking": "registered_Popen_plus_global_PPid_pgrp_session_starttime",
    "setup_commands_and_budgets": "unchanged",
    "resource_envelope": "Lean_memory_and_thread_options_no_preexec_fn_no_AS_or_DATA_cap",
}


def atomic_json(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + ".tmp." + str(threading.get_ident()))
    temporary.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")
    temporary.replace(path)


def process_stat(pid):
    try:
        raw = Path(f"/proc/{pid}/stat").read_text()
        close = raw.rindex(")")
        fields = raw[close + 2:].split()
        return {"pid": int(pid), "name": raw[raw.index("(") + 1:close],
                "state": fields[0], "ppid": int(fields[1]),
                "pgrp": int(fields[2]), "session": int(fields[3]),
                "threads": int(fields[17]), "start_ticks": int(fields[19]),
                "virtual_bytes": int(fields[20]),
                "rss_bytes": max(0, int(fields[21])) * os.sysconf("SC_PAGE_SIZE")}
    except (OSError, ValueError, IndexError):
        return None


def process_table():
    rows = {}
    for path in Path("/proc").iterdir():
        if path.name.isdigit():
            row = process_stat(int(path.name))
            if row is not None:
                rows[row["pid"]] = row
    return rows


def memory_counters(text, required):
    """Parse complete, nonnegative kB counters without silently assuming zero."""
    result = {}
    for line in text.splitlines():
        key, separator, value = line.partition(":")
        if separator and key in required:
            fields = value.split()
            if key in result or len(fields) != 2 or fields[1] != "kB" or not fields[0].isdigit():
                raise ValueError("invalid or duplicate memory counter: " + key)
            result[key] = int(fields[0]) * 1024
    if set(result) != set(required):
        raise ValueError("missing memory counters: " + ",".join(sorted(set(required) - set(result))))
    return result


def process_memory(row):
    """Add owned-memory accounting, checking identity across the /proc reads."""
    result = dict(row)
    if row["state"] == "Z":
        result.update(private_memory_bytes=0, memory_accounting="zombie")
        return result
    try:
        status = memory_counters(Path(f"/proc/{row['pid']}/status").read_text(),
                                 {"VmRSS", "RssAnon", "RssFile", "RssShmem", "VmSwap"})
        rollup = memory_counters(Path(f"/proc/{row['pid']}/smaps_rollup").read_text(), {"Swap"})
        current = process_stat(row["pid"])
        if current is None or current["start_ticks"] != row["start_ticks"] or current["state"] == "Z":
            result.update(private_memory_bytes=0, memory_accounting="exited_during_sample")
            return result
        swap = max(status["VmSwap"], rollup["Swap"])
        result.update(rss_status_bytes=status["VmRSS"], rss_anon_bytes=status["RssAnon"],
                      rss_file_bytes=status["RssFile"], rss_shmem_bytes=status["RssShmem"],
                      private_swap_bytes=status["VmSwap"], mappings_swap_bytes=rollup["Swap"],
                      accounted_swap_bytes=swap,
                      private_memory_bytes=status["RssAnon"] + status["RssShmem"] + swap,
                      memory_accounting="status_anon_shmem_plus_max_status_rollup_swap")
    except (OSError, ValueError) as error:
        current = process_stat(row["pid"])
        if current is None or current["start_ticks"] != row["start_ticks"] or current["state"] == "Z":
            result.update(private_memory_bytes=0, memory_accounting="exited_during_sample")
        else:
            result.update(private_memory_bytes=None, memory_accounting="unavailable",
                          memory_accounting_error=str(error))
    return result


def host_memory():
    result = {}
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            key, value = line.split(":", 1)
            if key in {"MemTotal", "MemAvailable", "SwapTotal", "SwapFree"}:
                result[key] = int(value.split()[0]) * 1024
    except (OSError, ValueError):
        pass
    root = Path("/sys/fs/cgroup")
    candidates = [root]
    try:
        for line in Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                relative = Path(line[3:].lstrip("/"))
                if ".." not in relative.parts:
                    current = root / relative
                    while current != root and current.is_relative_to(root):
                        candidates.insert(0, current)
                        current = current.parent
    except OSError:
        pass
    groups = []
    for base in dict.fromkeys(candidates):
        if not (base / "memory.current").exists():
            continue
        row = {"path": str(base)}
        for key in ("memory.current", "memory.max", "memory.peak"):
            try:
                raw = (base / key).read_text().strip()
                row[key] = int(raw) if raw.isdigit() else raw
            except OSError:
                pass
        for filename in ("memory.events", "memory.stat"):
            try:
                values = dict(line.split() for line in (base / filename).read_text().splitlines())
                keys = ("oom", "oom_kill", "oom_group_kill") if filename == "memory.events" else ("inactive_file", "anon", "file")
                row[filename] = {key: int(values[key]) for key in keys if key in values}
            except (OSError, ValueError):
                pass
        groups.append(row)
    result["cgroups"] = groups
    return result


def resource_limits(memory):
    capacities = [memory["MemTotal"]] if isinstance(memory.get("MemTotal"), int) else []
    capacities.extend(row["memory.max"] for row in memory.get("cgroups", [])
                      if isinstance(row.get("memory.max"), int) and row["memory.max"] > 0)
    private = [RESOURCE_POLICY["aggregate_private_memory_ceiling_bytes"]]
    for capacity in capacities:
        private.append(int(capacity * RESOURCE_POLICY["private_memory_capacity_fraction"]))
    available = memory.get("MemAvailable")
    if isinstance(available, int) and available > 0:
        private.append(int(available * RESOURCE_POLICY["private_memory_available_fraction"]))
    return {"aggregate_private_memory_bytes": min(private),
            "lean_memory_mb": RESOURCE_POLICY["lean_memory_mb"],
            "lean_threads": RESOURCE_POLICY["lean_threads"]}


def pressure_reason(memory, baseline):
    available = memory.get("MemAvailable")
    reserve = max(RESOURCE_POLICY["host_available_floor_bytes"],
                  int(memory.get("MemTotal", 0) * RESOURCE_POLICY["host_available_reserve_fraction"]))
    if isinstance(available, int) and available <= reserve:
        return "HOST_AVAILABLE_MEMORY_RESERVE"
    old = {row["path"]: row for row in baseline.get("cgroups", [])}
    for row in memory.get("cgroups", []):
        prior_events = old.get(row["path"], {}).get("memory.events", {})
        events = row.get("memory.events", {})
        if events.get("oom_kill", 0) > prior_events.get("oom_kill", 0):
            return "NEW_CGROUP_OOM_KILL"
        limit, current = row.get("memory.max"), row.get("memory.current")
        # An unbounded cgroup's cache-inclusive current is not active pressure.
        if isinstance(limit, int) and isinstance(current, int):
            reclaimable = row.get("memory.stat", {}).get("inactive_file", 0)
            headroom = limit - max(0, current - reclaimable)
            reserve = max(RESOURCE_POLICY["finite_cgroup_headroom_floor_bytes"],
                          min(RESOURCE_POLICY["finite_cgroup_headroom_ceiling_bytes"],
                              int(limit * RESOURCE_POLICY["finite_cgroup_reserve_fraction"])))
            if headroom < reserve:
                return "FINITE_CGROUP_MEMORY_RESERVE"
    return None


class OwnedProcesses:
    def __init__(self):
        self.lock = threading.Lock()
        self.roots = {}
        self.seen = set()

    def register(self, proc):
        row = process_stat(proc.pid)
        if row is None or row["pgrp"] != proc.pid or row["session"] != proc.pid:
            try:
                proc.kill()
            except ProcessLookupError:
                pass
            raise RuntimeError("Popen process did not expose its promised new session")
        with self.lock:
            self.roots[proc.pid] = row
            self.seen.add((row["pid"], row["start_ticks"]))
        return row

    def snapshot(self):
        sample_began = time.monotonic()
        table = process_table()
        with self.lock:
            roots, seen = dict(self.roots), set(self.seen)
        owned = {pid for pid, row in table.items() if (pid, row["start_ticks"]) in seen}
        for pid, row in table.items():
            for leader, root in roots.items():
                live_leader = table.get(leader)
                if live_leader and live_leader["start_ticks"] != root["start_ticks"]:
                    continue
                if row["start_ticks"] >= root["start_ticks"] and (
                        row["session"] == root["session"] or row["pgrp"] == root["pgrp"]):
                    owned.add(pid)
        changed = True
        while changed:
            additions = {pid for pid, row in table.items() if row["ppid"] in owned and pid not in owned
                         and row["start_ticks"] >= table[row["ppid"]]["start_ticks"]}
            changed = bool(additions)
            owned.update(additions)
        rows = [process_memory(table[pid]) for pid in sorted(owned) if pid != os.getpid()]
        with self.lock:
            self.seen.update((row["pid"], row["start_ticks"]) for row in rows)
        driver_stat = process_stat(os.getpid())
        driver = process_memory(driver_stat) if driver_stat is not None else None
        accounting = rows + ([driver] if driver else [])
        errors = [{"pid": row["pid"], "error": row["memory_accounting_error"]}
                  for row in accounting if "memory_accounting_error" in row]
        if driver is None:
            errors.append({"pid": os.getpid(), "error": "driver process identity is unavailable"})
        private = (sum(row["private_memory_bytes"] for row in accounting) if not errors else None)
        memory = host_memory()
        return {"owned_processes": rows, "driver": driver,
                "rss_sum_bytes": sum(row["rss_bytes"] for row in rows),
                "driver_plus_owned_rss_bytes": sum(row["rss_bytes"] for row in rows) + (driver or {}).get("rss_bytes", 0),
                "driver_plus_owned_private_memory_bytes": private,
                "memory_accounting_errors": errors,
                "snapshot_duration_seconds": round(time.monotonic() - sample_began, 6),
                "host_memory": memory, "load_average": os.getloadavg(),
                "disk_available_bytes": os.statvfs(".").f_bavail * os.statvfs(".").f_frsize}

    def terminate(self, number):
        snapshot = self.snapshot()
        rows = [row for row in snapshot["owned_processes"] if row["state"] != "Z"]
        # Individual start-time checks prevent PID reuse from targeting a
        # different process; a global scan also finds reparented session members.
        sent = []
        for row in rows:
            current = process_stat(row["pid"])
            if current and current["start_ticks"] == row["start_ticks"]:
                try:
                    os.kill(row["pid"], number)
                    sent.append(row["pid"])
                except ProcessLookupError:
                    pass
        return sent


class SubprocessProxy:
    def __init__(self, real, create):
        self.real, self.Popen = real, create

    def __getattr__(self, name):
        return getattr(self.real, name)


class Instrumentation:
    def __init__(self, original, results, compile_seconds=1800, compile_prefix="fast_diagnostic-"):
        self.original, self.results = original, Path(results)
        self.compile_seconds, self.compile_prefix = compile_seconds, compile_prefix
        self.active = None
        self.signal_handlers = {}
        self.invoke_lock = threading.Lock()

    def install_signal_receipts(self):
        def handler(number, frame):
            active = self.active
            record = {"event": "diagnostic_signal", "signal": number,
                      "formal_theorem_verified": False, "active_label": active["label"] if active else None}
            if active:
                record["snapshot"] = active["tracker"].snapshot()
                record["signaled_owned_pids"] = active["tracker"].terminate(signal.SIGTERM)
            atomic_json(self.results / "signal-receipt.json", record)
            print(json.dumps(record, sort_keys=True), flush=True)
            raise SystemExit(128 + number)
        for number in (signal.SIGTERM, signal.SIGINT):
            self.signal_handlers[number] = signal.getsignal(number)
            signal.signal(number, handler)

    def restore_signal_handlers(self):
        for number, handler in self.signal_handlers.items():
            signal.signal(number, handler)

    def __call__(self, command, cwd, results, label, env, timeout):
        with self.invoke_lock:
            return self._invoke(command, cwd, Path(results), label, env, timeout)

    def _invoke(self, command, cwd, results, label, env, timeout):
        compile_stage = label.startswith(self.compile_prefix)
        effective_timeout = min(timeout, self.compile_seconds) if compile_stage else timeout
        baseline = host_memory()
        limits = resource_limits(baseline) if compile_stage else None
        tracker = OwnedProcesses()
        self.active = {"label": label, "tracker": tracker}
        started = time.monotonic()
        state = {"event": "command_start", "label": label, "original_command": command,
                 "cwd": str(cwd), "original_timeout_seconds": timeout,
                 "effective_timeout_seconds": effective_timeout, "limits": limits,
                 "resource_policy": RESOURCE_POLICY, "resource_basis": baseline,
                 "formal_theorem_verified": False, "official_checked": False, "target_complete": False}
        atomic_json(results / (label + ".live.json"), state)
        print(json.dumps(state, sort_keys=True), flush=True)
        original_module = self.original.__globals__["subprocess"]
        launches = []

        def create(argv, *args, **kwargs):
            if not isinstance(argv, (list, tuple)) or list(argv) != list(command):
                raise RuntimeError("Unexpected Popen command in canonical invocation")
            if kwargs.get("start_new_session") is not True or kwargs.get("shell") or kwargs.get("preexec_fn"):
                raise RuntimeError("Canonical Popen must create a clean session without preexec_fn")
            executed = list(argv)
            envelope = None
            if compile_stage:
                if pressure_reason(host_memory(), baseline):
                    raise RuntimeError("Insufficient available memory before candidate launch")
                if executed[:3] != ["lake", "env", "lean"]:
                    raise RuntimeError("Resource bound expected the exact lake env lean candidate command")
                if any(x.startswith(("-M", "--memory")) for x in executed[3:]):
                    raise RuntimeError("Unexpected preexisting Lean memory option")
                if any(x.startswith(("-j", "--threads")) for x in executed[3:]):
                    raise RuntimeError("Unexpected preexisting Lean thread option")
                executed[3:3] = ["-M" + str(limits["lean_memory_mb"]),
                                 "-j" + str(limits["lean_threads"])]
                envelope = {"kind": "Lean_resource_options", "lean_memory_mb": limits["lean_memory_mb"],
                            "lean_threads": limits["lean_threads"], "RLIMIT_AS": None, "RLIMIT_DATA": None,
                            "virtual_limit_omission_reason": RESOURCE_POLICY["virtual_limit_omission_reason"]}
            proc = original_module.Popen(executed, *args, **kwargs)
            root = tracker.register(proc)
            launch = {"original_command": list(argv), "executed_command": executed,
                      "cwd": str(kwargs.get("cwd")), "environment_changed": False,
                      "registered_process": root, "resource_envelope": envelope}
            launches.append(launch)
            atomic_json(results / (label + ".popen.json"), launches)
            print(json.dumps({"event": "owned_process_registered", "label": label, **launch}, sort_keys=True), flush=True)
            return proc

        stopped = threading.Event()
        reason = None
        terminated_at = None
        offsets = {"stdout": 0, "stderr": 0}
        preview_bytes = 0

        def observe(final=False):
            nonlocal reason, terminated_at, preview_bytes
            snapshot = tracker.snapshot()
            snapshot.update(label=label, elapsed_seconds=round(time.monotonic() - started, 3))
            with (results / (label + ".resources.jsonl")).open("a") as stream:
                stream.write(json.dumps(snapshot, sort_keys=True) + "\n")
            if compile_stage and reason is None:
                if snapshot["memory_accounting_errors"]:
                    reason = "OWNED_MEMORY_ACCOUNTING_UNAVAILABLE"
                elif snapshot["driver_plus_owned_private_memory_bytes"] > limits["aggregate_private_memory_bytes"]:
                    reason = "OWNED_PRIVATE_MEMORY_CEILING"
                else:
                    reason = pressure_reason(snapshot["host_memory"], baseline)
                if reason:
                    terminated_at = time.monotonic()
                    killed = tracker.terminate(signal.SIGTERM)
                    print(json.dumps({"event": "resource_limit_termination", "label": label,
                                      "reason": reason, "signaled_owned_pids": killed}), flush=True)
            if terminated_at is not None and time.monotonic() - terminated_at > RESOURCE_POLICY["termination_grace_seconds"]:
                tracker.terminate(signal.SIGKILL)
            for stream in offsets:
                path = results / (label + "." + stream + ".log")
                if path.exists():
                    with path.open("rb") as handle:
                        handle.seek(offsets[stream])
                        chunk = handle.read(32768 if final else 8192)
                    offsets[stream] += len(chunk)
                    if chunk and preview_bytes < 2 * 1024**2:
                        preview_bytes += len(chunk)
                        for line in chunk.decode("utf-8", errors="replace").splitlines():
                            print("[" + label + "/" + stream + "] " + line[:8192], flush=True)
            state.update(elapsed_seconds=snapshot["elapsed_seconds"], latest_snapshot=snapshot,
                         bounded_termination=reason, preview_bytes=preview_bytes)
            atomic_json(results / (label + ".live.json"), state)
            return snapshot

        def monitor():
            nonlocal reason, terminated_at
            heartbeat = 0.0
            while not stopped.wait(RESOURCE_POLICY["sample_seconds"]):
                try:
                    snapshot = observe()
                    if snapshot["elapsed_seconds"] - heartbeat >= 10:
                        heartbeat = snapshot["elapsed_seconds"]
                        print(json.dumps({"event": "resource_heartbeat", "label": label,
                              "elapsed_seconds": heartbeat, "owned_processes": snapshot["owned_processes"],
                              "driver_plus_owned_rss_bytes": snapshot["driver_plus_owned_rss_bytes"],
                              "driver_plus_owned_private_memory_bytes": snapshot["driver_plus_owned_private_memory_bytes"],
                              "memory_accounting_errors": snapshot["memory_accounting_errors"],
                              "host_memory": snapshot["host_memory"]}, sort_keys=True), flush=True)
                except Exception as error:
                    print(json.dumps({"event": "telemetry_error", "label": label, "error": str(error)}), flush=True)
                    if compile_stage and reason is None:
                        reason, terminated_at = "MONITOR_FAILURE", time.monotonic()
                        tracker.terminate(signal.SIGTERM)

        self.original.__globals__["subprocess"] = SubprocessProxy(original_module, create)
        watcher = threading.Thread(target=monitor, daemon=True)
        watcher.start()
        code = None
        try:
            code = self.original(command, cwd, results, label, env, effective_timeout)
        finally:
            self.original.__globals__["subprocess"] = original_module
            stopped.set()
            watcher.join(timeout=3)
            observe(final=True)
            remaining = [row for row in tracker.snapshot()["owned_processes"] if row["state"] != "Z"]
            if remaining:
                reason = reason or "OWNED_PROCESSES_REMAINED_AFTER_INVOCATION"
                tracker.terminate(signal.SIGTERM)
                deadline = time.monotonic() + RESOURCE_POLICY["termination_grace_seconds"]
                while time.monotonic() < deadline and any(row["state"] != "Z" for row in tracker.snapshot()["owned_processes"]):
                    time.sleep(0.05)
                tracker.terminate(signal.SIGKILL)
            if compile_stage and code == 124:
                reason = reason or "DIAGNOSTIC_TIME_CEILING"
            effective_code = code if reason is None else (code if code not in (None, 0) else 125)
            state.update(event="command_finished", original_exit_code=code,
                         effective_exit_code=effective_code, bounded_termination=reason,
                         registered_launches=launches)
            atomic_json(results / (label + ".live.json"), state)
            print(json.dumps({"event": "command_finished", "label": label,
                              "original_exit_code": code, "effective_exit_code": effective_code,
                              "bounded_termination": reason, "elapsed_seconds": state["elapsed_seconds"]}), flush=True)
            self.active = None
        return effective_code
