#!/usr/bin/env python3
"""Targeted diagnostic continuation, never full Fin10 or registered acceptance.

Import exactly 54 authenticated successful objects from one failed geometry run.
Compile and independently kernel-check RouterFinal and HeavyMesh in a bounded child.
The production geometry and full donor verifiers are unchanged.
"""
import argparse
import hashlib
import signal
import subprocess
import time
import io
import json
import os
from pathlib import Path
import re
import sys
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HARNESS = HERE.parent / "harness"
sys.path.insert(0, str(HARNESS))
sys.path.insert(0, str(HERE))
from common import Recorder as BaseRecorder, binding, require_binding, utc, write_json
from validate import source_tokens
import recover_geometry as prior

SOURCE_COMMIT = "411383407e561f496c539e034d7542f10d30d556"
SOURCE_TREE = "a0b90431c2d1374cdb21fc1510a58064c754904c"
READER_BLOB = "75deb3b5d91380597d2ad9462f584ed6d47f0632"
ROOT = "verification/erdos128/session-3kmy/"
GEOMETRY_TARGETS = ["RouterFinal", "HeavyMesh", "OriginalSparseMesh", "GeometryContracts3kmy"]
COMPILE_TARGETS = ["RouterFinal", "HeavyMesh"]
AUDIT_THEOREMS = ["W160RouterFinal.finish", "W160ConcreteFan.heavy_mesh"]
ROUTER = {
    "bytes": 2885,
    "sha256": "ce4dca4c53a945a0cfa56618634b54540582885a3e280bae72a592e2035d41d7",
    "git_blob": "4ef80b468ff90478d828284a422d3ec8d54c911b",
}
HEAVY = {
    "bytes": 17036,
    "sha256": "c62856b23a18646f56db2b82ee36e21b28cba7ed7f553965b5f8a82e26c3fd19",
    "git_blob": "1667d9b2a791d48d875b02793687e200c6d1676b",
}
ISOLATION_TIMEOUT_SECONDS = 300
ISOLATION_DERIVATIONS = [
    {
        "appended_utf8": "#check W160ConcreteFan.cover884\n",
        "bytes": 152,
        "git_blob": "b512ae3d41477b8e14834347aa688bc712d3a8c9",
        "module": "E128HeavyImportsProbe3kmy",
        "sha256": "0035dabf515c80e77740e48860c5db97671837d2186013a44dcb2524ebfb928e",
        "slice_end": 120,
        "slice_start": 0
    },
    {
        "appended_utf8": "\nend W160ConcreteFan\n",
        "bytes": 1852,
        "git_blob": "bfd5b6f7d6210510bf6dc7b2087670e91ebaebee",
        "module": "E128HeavyTopSpanProbe3kmy",
        "sha256": "f533b79e6976d6d5ba96092974a0191c2438cc8b9adcdaf116b8c5e944e61d5c",
        "slice_end": 1831,
        "slice_start": 0
    },
    {
        "module": "E128HeavyChunk00Probe3kmy",
        "bytes": 7578,
        "sha256": "1b825404702c7f3400d87af8b3295363e6a7f3202e446c8bf80a4afc3682cae2",
        "git_blob": "9807800be83296827d1ebff88c12d8be8f54448f",
        "slice_start": 0,
        "slice_end": 7557,
        "appended_utf8": "\nend W160ConcreteFan\n"
    },
    {
        "module": "E128HeavyChunk10Probe3kmy",
        "bytes": 14121,
        "sha256": "8e3f83758b08e38fe73faa36e21799046bb308c68cd1e83ea667f70668f55b41",
        "git_blob": "25df0e0fbfabdd032b6fa78bb9e745835fe64499",
        "slice_start": 0,
        "slice_end": 14100,
        "appended_utf8": "\nend W160ConcreteFan\n"
    }
]
GEOMETRY_THEOREMS = [
    "W160ConcreteFan.heavy_mesh",
    "W160ConcreteFan.sparse_of_cells",
    "GeometryContracts3kmy.rows_identity",
    "GeometryContracts3kmy.neighbors_identity",
    "GeometryContracts3kmy.heavy_mesh_literal",
    "GeometryContracts3kmy.certificate_meaning",
    "GeometryContracts3kmy.sparse_of_cells_literal",
]
DIAGNOSTIC = re.compile(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.")
KERNEL_BAD = re.compile(rb"\berror:|sorryAx|declaration uses .sorry.")
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir")


class Recorder(BaseRecorder):
    """Original process receipts plus sampled RSS enforcement for Lean processes only."""
    poll_seconds = 0.05
    grace_seconds = 10.0

    def __init__(self, directory):
        super().__init__(directory)
        self.rss_budget_bytes = None

    @staticmethod
    def process_info(pid):
        text = Path("/proc") / str(pid) / "stat"
        raw = text.read_text()
        end = raw.rfind(")")
        if end < 0:
            raise ValueError("Malformed process stat command field")
        fields = raw[end + 1:].split()
        if len(fields) < 22 or int(raw[:raw.find("(")].strip()) != pid:
            raise ValueError("Incomplete process stat identity")
        rss_pages = int(fields[21])
        if rss_pages < 0:
            raise ValueError("Negative process resident memory")
        return {"pid": pid, "state": fields[0], "ppid": int(fields[1]),
                "pgrp": int(fields[2]), "session": int(fields[3]),
                "starttime_ticks": int(fields[19]),
                "rss_bytes": rss_pages * os.sysconf("SC_PAGE_SIZE")}

    @classmethod
    def group_snapshot(cls, group, leader_start):
        rows = []
        for path in Path("/proc").iterdir():
            if not path.name.isdigit():
                continue
            pid = int(path.name)
            try:
                row = cls.process_info(pid)
            except (FileNotFoundError, ProcessLookupError):
                continue
            except Exception:
                # Read/parse failures are not silently treated as zero memory.
                # Distinguish a demonstrably vanished process from an unknown observation.
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    continue
                raise
            if row["pgrp"] != group:
                continue
            if row["session"] != group or row["starttime_ticks"] < leader_start:
                raise ValueError("Process group/session identity changed")
            if pid == group and row["starttime_ticks"] != leader_start:
                raise ValueError("Leader PID was recycled")
            rows.append(row)
        return rows

    @staticmethod
    def signal_owned_group(proc, group, leader_start, sig):
        if proc is None or proc.returncode is not None or group != proc.pid:
            raise ValueError("Owned group leader is absent or already reaped")
        if group <= 1 or group in {os.getpgrp(), os.getsid(0)}:
            raise ValueError("Refuse to signal the monitor or an unsafe process group")
        if signal.getsignal(signal.SIGCHLD) != signal.SIG_DFL:
            raise ValueError("Child-reaping signal handler changed")
        # This single-threaded recorder never poll()/wait()s before group cleanup.
        # WNOWAIT proves the exact child is still ours without releasing its PID.
        value = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
        if value is not None and value.si_pid != proc.pid:
            raise ValueError("Unexpected owned-child wait identity")
        try:
            os.killpg(group, sig)
            gone = False
        except ProcessLookupError:
            gone = True
        return {"signal": int(sig), "group": group, "already_gone": gone,
                "anchor": "owned unreaped start_new_session child verified with waitid WNOWAIT",
                "anchor_pid": proc.pid, "anchor_starttime_ticks": leader_start,
                "initial_proc_identity_observed": leader_start is not None}

    def run(self, label, command, *, cwd, env=None, timeout=1800, required=True):
        version_query = (label == "compiler-version" and len(command) == 2
                         and Path(str(command[0])).name == "lean" and str(command[1]) == "--version")
        if Path(str(command[0])).name not in {"lean", "leanchecker"} or version_query:
            # An exact read-only version query is not proof execution and can finish
            # before an RSS sample. Every actual Lean proof/checker command is monitored.
            return super().run(label, command, cwd=cwd, env=env, timeout=timeout, required=required)
        return self.run_monitored(label, command, cwd=cwd, env=env,
                                  timeout=timeout, required=required)

    def run_monitored(self, label, command, *, cwd, env=None, timeout=1800, required=True):
        if not re.fullmatch(r"[A-Za-z0-9_.-]+", label):
            raise ValueError("Unsafe log label")
        budget = self.rss_budget_bytes
        if type(budget) is not int or budget <= 0:
            raise ValueError("No usable resident-memory budget; refuse to launch process")
        if not all(hasattr(os, name) for name in ("waitid", "P_PID", "WEXITED", "WNOHANG", "WNOWAIT")):
            raise ValueError("Nonreaping owned-child observations are unavailable; refuse to launch process")
        if signal.getsignal(signal.SIGCHLD) != signal.SIG_DFL:
            raise ValueError("Nondefault child-reaping handler; refuse to launch process")
        stem = f"{len(self.commands):04d}-{label}"
        out, err = self.root / (stem + ".stdout"), self.root / (stem + ".stderr")
        samples_path = self.root / (stem + ".rss.jsonl")
        monitor_path = self.root / (stem + ".rss-monitor.json")
        record = {"label": label, "command": [str(x) for x in command],
                  "cwd": str(Path(cwd).resolve()), "started_at_utc": utc(), "timeout_seconds": timeout}
        monitor = {
            "schema_version": 1, "kind": "SAMPLED_PROCESS_GROUP_RSS_MONITOR",
            "budget_bytes": budget, "poll_seconds": self.poll_seconds,
            "scope": "Only the new compiler/checker process group; the monitor and uploader are outside it.",
            "interpretation": "Sampled sum of process-level RSS. Threads are not counted separately; shared "
                              "pages may be counted repeatedly. This is not an instantaneous hard memory bound.",
            "peak_sampled_group_rss_bytes": 0, "sample_count": 0,
            "positive_live_sample_count": 0,
            "threshold_breached": False, "monitor_failure": None,
            "orphaned_live_members": False, "termination_signals": [],
        }
        start = time.monotonic()
        proc = None
        leader_start = None
        group = None
        known = {}
        pidfd = None
        launch_error = None
        leader_reaped = False

        def remember(rows):
            for row in rows:
                old = known.get(row["pid"])
                if old is not None and old != row["starttime_ticks"]:
                    raise ValueError("Observed process PID changed its start identity")
                known[row["pid"]] = row["starttime_ticks"]

        def observe_exit_without_reaping():
            if leader_reaped or proc is None or proc.returncode is not None:
                raise ValueError("Owned leader is no longer held unreaped")
            if signal.getsignal(signal.SIGCHLD) != signal.SIG_DFL:
                raise ValueError("Child-reaping signal handler changed")
            value = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
            if value is not None:
                if value.si_pid != proc.pid:
                    raise ValueError("Unexpected owned-child wait identity")
                monitor["leader_exit_observation"] = {
                    "pid": value.si_pid, "code": value.si_code, "status": value.si_status,
                    "method": "waitid WEXITED|WNOHANG|WNOWAIT; child remains unreaped",
                }
            return value

        def signal_group(sig):
            try:
                if leader_reaped:
                    raise ValueError("Owned leader is no longer held unreaped")
                # The original isolated group cannot be recycled while its owned
                # leader remains waitable, including when /proc becomes unreadable.
                item = self.signal_owned_group(proc, group, leader_start, sig)
                monitor["termination_signals"].append({**item, "at_utc": utc()})
                return True
            except Exception as exc:
                monitor.setdefault("signal_errors", []).append(type(exc).__name__ + ": " + str(exc))
                return False

        def stop_owned_processes():
            nonlocal leader_reaped
            # Keep the leader unreaped until group termination is complete, including when
            # /proc observations fail. Only this fresh isolated group can receive signals.
            sent = bool(group is not None and signal_group(signal.SIGTERM))
            if not sent and proc is not None and not leader_reaped:
                # Popen still owns an unreaped child. A pidfd, when available, avoids numeric-PID reuse.
                try:
                    if pidfd is not None and hasattr(signal, "pidfd_send_signal"):
                        signal.pidfd_send_signal(pidfd, signal.SIGTERM)
                        how = "leader_pidfd"
                        monitor["termination_signals"].append({"signal": int(signal.SIGTERM),
                                                              "fallback": how, "at_utc": utc()})
                    else:
                        monitor["cleanup_failure"] = "No safe group anchor or leader pidfd is available"
                except ProcessLookupError:
                    pass
            deadline = time.monotonic() + self.grace_seconds
            live = None
            while time.monotonic() < deadline:
                try:
                    exited = observe_exit_without_reaping() is not None
                except Exception as exc:
                    monitor.setdefault("cleanup_observation_errors", []).append(
                        type(exc).__name__ + ": " + str(exc))
                    exited = False
                if group is not None and leader_start is not None:
                    try:
                        rows = self.group_snapshot(group, leader_start)
                        remember(rows)
                        live = [x for x in rows if x["state"] not in {"Z", "X"}]
                    except Exception as exc:
                        monitor.setdefault("cleanup_observation_errors", []).append(
                            type(exc).__name__ + ": " + str(exc))
                        live = None
                if exited and live == []:
                    break
                time.sleep(self.poll_seconds)
            if live != [] or not exited:
                killed = False
                if group is not None:
                    killed = signal_group(signal.SIGKILL)
                if not killed and proc is not None and not leader_reaped:
                    if pidfd is not None and hasattr(signal, "pidfd_send_signal"):
                        try:
                            signal.pidfd_send_signal(pidfd, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                    else:
                        monitor["cleanup_failure"] = "No safe leader pidfd is available after group signal failure"
                # Continue observing after SIGKILL, with the leader still held unreaped.
                deadline = time.monotonic() + self.grace_seconds
                while time.monotonic() < deadline:
                    try:
                        exited = observe_exit_without_reaping() is not None
                        if group is not None and leader_start is not None:
                            rows = self.group_snapshot(group, leader_start)
                            remember(rows)
                            live = [x for x in rows if x["state"] not in {"Z", "X"}]
                        if exited and live == []:
                            break
                    except Exception as exc:
                        monitor.setdefault("cleanup_observation_errors", []).append(
                            type(exc).__name__ + ": " + str(exc))
                        live = None
                    time.sleep(self.poll_seconds)
            # Observe the group before releasing its unreaped leader PID. Unknown group
            # observations remain a failure even though the owned group was signalled.
            if group is not None and leader_start is not None:
                try:
                    remaining = self.group_snapshot(group, leader_start)
                    monitor["remaining_group_members"] = remaining
                    if any(x["state"] not in {"Z", "X"} for x in remaining):
                        monitor["cleanup_failure"] = "Live group members remain after termination"
                except Exception as exc:
                    monitor["cleanup_failure"] = type(exc).__name__ + ": " + str(exc)
            if proc is not None:
                try:
                    proc.wait(timeout=self.grace_seconds)
                    leader_reaped = True
                    monitor["owned_leader_reaped"] = True
                except subprocess.TimeoutExpired:
                    monitor["cleanup_failure"] = "Owned leader did not exit after termination attempts"

        with out.open("wb") as stdout, err.open("wb") as stderr, samples_path.open("w") as samples:
            try:
                proc = subprocess.Popen(record["command"], cwd=cwd, env=env,
                                        stdout=stdout, stderr=stderr, start_new_session=True)
                group = proc.pid
                if hasattr(os, "pidfd_open"):
                    try:
                        pidfd = os.pidfd_open(proc.pid, 0)
                    except ProcessLookupError:
                        pass
                first = self.process_info(proc.pid)
                if first["pgrp"] != proc.pid or first["session"] != proc.pid:
                    raise ValueError("Child was not launched in its own isolated session/group")
                if proc.pid <= 1 or proc.pid in {os.getpgrp(), os.getsid(0)}:
                    raise ValueError("Unsafe child group identity")
                leader_start = first["starttime_ticks"]
                known[proc.pid] = leader_start
                monitor["leader"] = first
                monitor["leader_pidfd_opened"] = pidfd is not None
                while True:
                    try:
                        rows = self.group_snapshot(group, leader_start)
                        remember(rows)
                        total = sum(row["rss_bytes"] for row in rows)
                        monitor["sample_count"] += 1
                        live_rss = sum(row["rss_bytes"] for row in rows if row["state"] not in {"Z", "X"})
                        if live_rss > 0:
                            monitor["positive_live_sample_count"] += 1
                        monitor["peak_sampled_group_rss_bytes"] = max(
                            monitor["peak_sampled_group_rss_bytes"], total)
                        samples.write(json.dumps({"seconds": round(time.monotonic() - start, 6),
                                                  "group_rss_bytes": total, "members": rows},
                                                 sort_keys=True) + "\n")
                        samples.flush()
                        if total > budget:
                            monitor["threshold_breached"] = True
                            monitor["breach_sample"] = {"group_rss_bytes": total, "members": rows}
                    except Exception as exc:
                        monitor["monitor_failure"] = type(exc).__name__ + ": " + str(exc)
                    if time.monotonic() - start >= timeout:
                        record["timed_out"] = True
                    if monitor["threshold_breached"] or monitor["monitor_failure"] or record.get("timed_out"):
                        stop_owned_processes()
                        break
                    observed_exit = observe_exit_without_reaping()
                    if observed_exit is not None:
                        try:
                            rows = self.group_snapshot(group, leader_start)
                            remember(rows)
                            live = [x for x in rows if x["state"] not in {"Z", "X"}]
                            if live:
                                monitor["orphaned_live_members"] = True
                                monitor["orphan_members_at_leader_exit"] = live
                                stop_owned_processes()
                            else:
                                proc.wait(timeout=self.grace_seconds)
                                leader_reaped = True
                                monitor["owned_leader_reaped"] = True
                        except Exception as exc:
                            monitor["monitor_failure"] = type(exc).__name__ + ": " + str(exc)
                            stop_owned_processes()
                        break
                    time.sleep(self.poll_seconds)
            except Exception as exc:
                if proc is None:
                    launch_error = type(exc).__name__ + ": " + str(exc)
                else:
                    monitor["monitor_failure"] = type(exc).__name__ + ": " + str(exc)
                    stop_owned_processes()
            finally:
                if pidfd is not None:
                    os.close(pidfd)
        monitor["ended_at_utc"] = utc()
        monitor["observed_identities"] = [{"pid": pid, "starttime_ticks": tick}
                                         for pid, tick in sorted(known.items())]
        monitor["samples"] = {"path": samples_path.name, **binding(samples_path)}
        if monitor["positive_live_sample_count"] == 0 and monitor["monitor_failure"] is None:
            monitor["monitor_failure"] = "No positive resident-memory observation of a live owned group"
        monitor_failed = bool(monitor["threshold_breached"] or monitor["monitor_failure"]
                              or monitor["orphaned_live_members"] or monitor.get("cleanup_failure")
                              or monitor["positive_live_sample_count"] == 0)
        monitor["gate_passed"] = not monitor_failed
        write_json(monitor_path, monitor)
        record.update({"ended_at_utc": utc(), "seconds": round(time.monotonic() - start, 6),
                       "exit_code": proc.returncode if proc is not None else None,
                       "stdout": {"path": out.name, **binding(out)},
                       "stderr": {"path": err.name, **binding(err)},
                       "rss_monitor": {"path": monitor_path.name, **binding(monitor_path)},
                       "resource_gate_failed": monitor_failed})
        if launch_error:
            record["launch_error"] = launch_error
        self.commands.append(record)
        write_json(self.root / "commands.json", self.commands)
        print(f"{label}: exit={record['exit_code']} seconds={record['seconds']} "
              f"sampled_rss_peak={monitor['peak_sampled_group_rss_bytes']} "
              f"rss_gate={'failed' if monitor_failed else 'passed'}", flush=True)
        # These failures are permanent even when a terminated child exits zero.
        if monitor_failed:
            raise RuntimeError(label + " resident-memory monitoring gate failed; see original monitor receipt")
        if required and (record["exit_code"] != 0 or record.get("timed_out") or launch_error):
            raise RuntimeError(label + " failed; see original byte streams")
        return record, out.read_bytes(), err.read_bytes()

def check(condition, label):
    if not condition:
        raise ValueError(label)


RESOURCE_FRACTION_NUMERATOR = 3
RESOURCE_FRACTION_DENOMINATOR = 5
MINIMUM_RSS_BUDGET_BYTES = 512 * 1024 * 1024


def resource_snapshot():
    """Observe Linux host/cgroup budgets; no limit is raised or changed here."""
    import resource
    mem = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        fields = line.replace(":", "").split()
        if len(fields) >= 2 and fields[0] in {"MemTotal", "MemAvailable"}:
            check(len(fields) == 3 and fields[2] == "kB", "Unexpected Linux memory units")
            mem[fields[0]] = int(fields[1]) * 1024
    check(set(mem) == {"MemTotal", "MemAvailable"} and all(x > 0 for x in mem.values()),
          "Cannot determine physical/available runner memory")

    def unescape_mount(value):
        return re.sub(r"\\([0-7]{3})", lambda m: chr(int(m.group(1), 8)), value)

    groups = []
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        hierarchy, controllers, path = line.split(":", 2)
        if controllers == "" or "memory" in controllers.split(","):
            groups.append(("cgroup2" if controllers == "" else "cgroup", path))
    cgroup_rows = []
    seen = set()
    mapped_groups = set()
    for line in Path("/proc/self/mountinfo").read_text().splitlines():
        before, separator, after = line.partition(" - ")
        if not separator:
            continue
        left, right = before.split(), after.split()
        if len(left) < 5 or len(right) < 3 or right[0] not in {"cgroup", "cgroup2"}:
            continue
        if right[0] == "cgroup" and "memory" not in right[2].split(","):
            continue
        mount_root = Path(unescape_mount(left[3]))
        mount = Path(unescape_mount(left[4]))
        for kind, group_path in groups:
            if kind != right[0]:
                continue
            group = Path(group_path)
            try:
                tail = group.relative_to(mount_root)
            except ValueError:
                continue
            current = mount / tail
            mapped_groups.add((kind, group_path))
            check(current == mount or mount in current.parents, "Escaping cgroup mount")
            while True:
                limit_file = current / ("memory.max" if kind == "cgroup2" else "memory.limit_in_bytes")
                usage_file = current / ("memory.current" if kind == "cgroup2" else "memory.usage_in_bytes")
                if limit_file.is_file() and str(limit_file) not in seen:
                    seen.add(str(limit_file))
                    raw = limit_file.read_text().strip()
                    finite = None if raw == "max" else int(raw)
                    # Linux cgroup v1 uses a value near LONG_MAX for no finite limit.
                    if finite is not None and finite >= 2 ** 60:
                        finite = None
                    check(finite is None or finite > 0, "Invalid cgroup memory limit")
                    usage = int(usage_file.read_text().strip()) if usage_file.is_file() else None
                    check(usage is None or usage >= 0, "Invalid cgroup memory usage")
                    cgroup_rows.append({
                        "limit_file": str(limit_file), "raw_limit": raw, "limit_bytes": finite,
                        "usage_file": str(usage_file), "usage_bytes": usage,
                        "headroom_bytes": None if finite is None or usage is None
                        else max(0, finite - usage),
                    })
                if current == mount:
                    break
                current = current.parent
    observation_errors = []
    if not set(groups) <= mapped_groups:
        observation_errors.append("Unable to map all process memory cgroups")
    if groups and not cgroup_rows:
        observation_errors.append("Memory cgroup exists but no controls were read")
    if any(row["limit_bytes"] is not None and row["usage_bytes"] is None for row in cgroup_rows):
        observation_errors.append("Finite cgroup memory limit has no readable current usage")

    candidates = [
        {"kind": "physical_total", "bytes": mem["MemTotal"]},
        {"kind": "physical_available", "bytes": mem["MemAvailable"]},
    ]
    for row in cgroup_rows:
        if row["limit_bytes"] is not None:
            candidates.append({"kind": "cgroup_limit", "path": row["limit_file"],
                               "bytes": row["limit_bytes"]})
        if row["headroom_bytes"] is not None:
            candidates.append({"kind": "cgroup_headroom", "path": row["usage_file"],
                               "bytes": row["headroom_bytes"]})
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    budget = min(row["bytes"] for row in candidates)
    cap = budget * RESOURCE_FRACTION_NUMERATOR // RESOURCE_FRACTION_DENOMINATOR
    cap = cap // (1024 * 1024) * (1024 * 1024)
    status = {}
    for line in Path("/proc/self/status").read_text().splitlines():
        if line.startswith(("VmSize:", "VmRSS:")):
            fields = line.split()
            check(fields[2] == "kB", "Unexpected process memory units")
            status[fields[0].rstrip(":")] = int(fields[1]) * 1024
    return {
        "schema_version": 1, "kind": "E128_HEAVY_MESH_RSS_RESOURCE_REPORT",
        "status": "observed" if not observation_errors else "unusable_missing_cgroup_bounds",
        "observation_errors": observation_errors,
        "session_id": "sess-20261214-0602-3kmy", "observed_at_utc": utc(),
        "physical_memory_bytes": mem, "cgroups": cgroup_rows,
        "candidate_budgets": candidates, "limiting_budget_bytes": budget,
        "fraction": [RESOURCE_FRACTION_NUMERATOR, RESOURCE_FRACTION_DENOMINATOR],
        "proposed_RSS_budget_bytes": cap if not observation_errors else None,
        "minimum_useful_RSS_budget_bytes": MINIMUM_RSS_BUDGET_BYTES,
        "inherited_RLIMIT_AS": {"soft": soft, "hard": hard},
        "current_process_memory_bytes": status,
        "interpretation": "Budget for sampled compiler/checker process-group resident memory. "
                          "Address-space limits are observed only and are never changed. This is not "
                          "an instantaneous hard memory bound or evidence of any earlier OOM. "
                          "The monitor, shell, runner and later artifact upload remain outside this budget.",
    }


def configure_resident_memory_budget(report_path, rec):
    import resource
    old_raw = Path(report_path).read_bytes()
    old = json.loads(old_raw)
    check(old.get("kind") == "E128_HEAVY_MESH_RSS_RESOURCE_REPORT"
          and old.get("schema_version") == 1 and old.get("fraction") == [3, 5],
          "Invalid pre-proof resident-memory report")
    current = resource_snapshot()
    (rec.root / "resource-report-before-proof.json").write_bytes(old_raw)
    write_json(rec.root / "resource-report-current.json", current)
    check(old.get("status") == current.get("status") == "observed",
          "Cannot monitor safely without complete memory/cgroup observations")
    prior_budget = old.get("proposed_RSS_budget_bytes")
    check(type(prior_budget) is int and prior_budget >= 0, "Invalid reported resident-memory budget")
    budget = min(prior_budget, current["proposed_RSS_budget_bytes"])
    check(budget >= MINIMUM_RSS_BUDGET_BYTES, "Insufficient observed memory for a bounded proof child")
    rec.rss_budget_bytes = budget
    limits = resource.getrlimit(resource.RLIMIT_AS)
    result = {
        "applied_group_RSS_budget_bytes": budget,
        "unchanged_RLIMIT_AS": {"soft": limits[0], "hard": limits[1]},
        "pre_proof_report": binding(rec.root / "resource-report-before-proof.json"),
        "fresh_report": binding(rec.root / "resource-report-current.json"),
        "poll_seconds": rec.poll_seconds,
        "scope": "Sampled process-group RSS for each compiler/checker; Python monitor, shell and uploader "
                 "are outside this budget. No address-space limit is changed.",
    }
    write_json(rec.root / "resident-memory-budget.json", result)
    print("E128_HEAVY_MESH_GROUP_RSS_BUDGET " + json.dumps(result, sort_keys=True), flush=True)
    return result


def observe_mathlib_private_object(runtime, rec, label):
    path = Path(runtime["formal_directory"]) / (
        ".lake/packages/mathlib/.lake/build/lib/lean/"
        "Mathlib/Analysis/Normed/Module/Multilinear/Basic.olean.private")
    report_path = rec.root / (label + "-mathlib-private-object.json")
    record = {"path": str(path), "observed_at_utc": utc(), "exists": False,
              "regular_file": False, "readable": False}
    try:
        record["exists"] = path.exists()
        record["regular_file"] = path.is_file()
        if record["regular_file"]:
            size = path.stat().st_size
            sha = hashlib.sha256()
            blob = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
            actual = 0
            with path.open("rb") as source:
                for chunk in iter(lambda: source.read(1024 * 1024), b""):
                    actual += len(chunk); sha.update(chunk); blob.update(chunk)
            check(actual == size, "Mathlib private object size changed while reading")
            record["binding"] = {"bytes": actual, "sha256": sha.hexdigest(), "git_blob": blob.hexdigest()}
            record["readable"] = True
    except Exception as exc:
        record["observation_error"] = {"type": type(exc).__name__, "errno": getattr(exc, "errno", None),
                                       "message": str(exc)}
    write_json(report_path, record)
    check(record["exists"] and record["regular_file"] and record["readable"],
          "Expected Mathlib private object is absent, nonregular or unreadable; see exact observation")
    return {"file": record, "receipt": {"path": report_path.name, **binding(report_path)}}

def derive_isolation_sources(heavy):
    """Four exact, separately named source prefixes; none replaces HeavyMesh."""
    prior.require_binding(heavy, HEAVY, "Original HeavyMesh bytes changed before isolation")
    imports_marker = b"namespace W160RouterFinal\n"
    top_span_marker = b"#print axioms topSpan\n"
    chunk_markers = [b"#print axioms linkedChunk00_3kmy\n", b"#print axioms linkedChunk10_3kmy\n"]
    check(all(heavy.count(marker) == 1 for marker in [imports_marker, top_span_marker] + chunk_markers),
          "Ambiguous immutable HeavyMesh prefix boundaries")
    ends = [heavy.index(imports_marker), heavy.index(top_span_marker) + len(top_span_marker)]
    ends += [heavy.index(marker) + len(marker) for marker in chunk_markers]
    suffixes = [b"#check W160ConcreteFan.cover884\n"] + [b"\nend W160ConcreteFan\n"] * 3
    result = []
    for spec, end, suffix in zip(ISOLATION_DERIVATIONS, ends, suffixes):
        check(spec["slice_start"] == 0 and spec["slice_end"] == end
              and spec["appended_utf8"].encode() == suffix,
              "Changed isolation source derivation")
        source = heavy[:end] + suffix
        prior.require_binding(source, spec, "Generated isolation source binding changed")
        check(re.findall(rb"(?m)^import ([A-Za-z_][A-Za-z0-9_]*)$", source)
              == [b"FaceLayer9", b"ConeCovers", b"RouterFinal"],
              "Isolation source must have only the original three imports")
        source_tokens(source.decode(), spec["module"] + ".lean")
        result.append((spec, source))
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repository")
    ap.add_argument("--source-commit")
    ap.add_argument("--runtime")
    ap.add_argument("--output")
    ap.add_argument("--resource-report", required=True)
    ap.add_argument("--report-resources", action="store_true")
    args = ap.parse_args()
    if args.report_resources:
        snapshot = resource_snapshot()
        path = Path(args.resource_report).resolve()
        path.parent.mkdir(parents=True, exist_ok=True)
        write_json(path, snapshot)
        print(json.dumps(snapshot, sort_keys=True), flush=True)
        return 0
    if not all((args.repository, args.source_commit, args.runtime, args.output)):
        ap.error("proof mode requires repository, source-commit, runtime and output")
    repo = Path(args.repository).resolve()
    runtime_path = Path(args.runtime).resolve()
    rec = Recorder(args.output)
    build = rec.root / "objects"
    build.mkdir()
    result = {
        "schema_version": 1,
        "kind": "RSS_BOUNDED_HEAVY_MESH_DIAGNOSTIC_PROBE",
        "status": "running", "phase": "resource_environment", "started_at_utc": utc(),
        "session_id": "sess-20261214-0602-3kmy",
        "source_commit": args.source_commit,
        "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"),
        "registered_stock_verdict": None, "full_donor_acceptance": None,
        "scope": "54 prior successful objects; two fresh RouterFinal/HeavyMesh modules; two named axiom audits. "
                 "Uncompiled OriginalSparseMesh and GeometryContracts3kmy sources are authenticated only. "
                 "No full geometry, sparse-half donor or registered acceptance. Full verifier remains required.",
        "targets": COMPILE_TARGETS, "geometry_source_tail": GEOMETRY_TARGETS, "stages": [], "sources": [], "objects": [],
        "isolation": {
            "status": "not_started", "sources": [], "stages": [], "objects": [],
            "private_object_receipts": [], "per_command_timeout_seconds": ISOLATION_TIMEOUT_SECONDS,
            "scope": "Four standalone diagnostic prefixes derived from exact HeavyMesh bytes. Their modules "
                     "are never imported by original sources or the original named-axiom audit and never "
                     "substitute for the original RouterFinal/HeavyMesh compile/kernel/axiom gate.",
        },
        "probe_source": binding(Path(__file__)),
    }
    try:
        result["resident_memory_budget"] = configure_resident_memory_budget(args.resource_report, rec)
        result["phase"] = "authentication_and_proof"
        check(args.source_commit == SOURCE_COMMIT, "Unreviewed patched source commit")
        check(binding(HERE / "recover_geometry.py")["git_blob"] == READER_BLOB,
              "Authenticated prior diagnostic reader changed")
        check(os.environ.get("GITHUB_REPOSITORY") == prior.REPOSITORY,
              "Wrong hosted repository")
        token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
        check(bool(token), "Read-only Actions token missing")
        old_dir = rec.root / "prior"
        old_dir.mkdir()
        # Reuse the exact accepted metadata/redirect/ZIP/request authentication.
        # A second exact-digest download supplies objects without altering that reader.
        prior.inspect(token, old_dir)
        archive = prior.archive_bytes(token)
        (old_dir / "geometry-original.zip").write_bytes(archive)
        old_request = json.loads((old_dir / "request.json").read_bytes())
        old_runtime = json.loads((old_dir / "runtime.json").read_bytes())
        old_verdict = json.loads((old_dir / "verdict.json").read_bytes())
        commands = json.loads((old_dir / "commands.json").read_bytes())
        runtime = json.loads(runtime_path.read_bytes())
        (rec.root / "runtime.json").write_bytes(runtime_path.read_bytes())
        result["runtime"] = binding(runtime_path)
        result["prior_request"] = binding(old_dir / "request.json")
        result["prior_artifact"] = {
            "id": prior.ARTIFACT_ID, "run_id": prior.RUN_ID,
            "event_commit": prior.EVENT_COMMIT, "source_commit": prior.SOURCE_COMMIT,
            "bytes": prior.ARTIFACT_BYTES, "sha256": prior.ARTIFACT_SHA256,
        }
        check(len(commands) == 171, "Unexpected original command coverage")
        check(old_request["theorems"] == GEOMETRY_THEOREMS, "Original named theorem set changed")
        check(old_verdict.get("common_reuse", {}).get("fresh_current_kernel_status") == "passed"
              and old_verdict["common_reuse"].get("fresh_current_kernel_count") == 8,
              "Original common kernel gate missing")
        for filename, expected in old_request["harness_files"].items():
            check(re.fullmatch(r"[A-Za-z0-9_.-]+", filename), "Unsafe harness name")
            require_binding(HARNESS / filename, expected)
        pins = json.loads((HARNESS / "pins.json").read_bytes())
        require_binding(HARNESS / "pins.json", old_request["pins"])
        for key in ("schema_version", "status", "pins", "compiler_version",
                    "package_revisions", "mathlib_root_object", "binaries"):
            check(runtime.get(key) == old_runtime.get(key), "Changed runtime fingerprint: " + key)
        check(runtime["status"] == "prepared"
              and runtime["package_revisions"] == pins["packages"],
              "Unprepared or incorrectly pinned runtime")
        for name in ("lean", "leanchecker", "lake"):
            binary = Path(runtime[{"lean": "compiler", "leanchecker": "checker", "lake": "lake"}[name]])
            require_binding(binary, runtime["binaries"][name])
        formal = Path(runtime["formal_directory"])
        require_binding(formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean",
                        runtime["mathlib_root_object"])
        compiler, checker = Path(runtime["compiler"]), Path(runtime["checker"])
        result["phase"] = "private_object_environment"
        result["mathlib_private_object"] = observe_mathlib_private_object(runtime, rec, "preflight")
        result["private_object_precompile_receipts"] = []
        result["phase"] = "authentication_and_proof"
        env = {k: v for k, v in os.environ.items() if k not in {"GH_TOKEN", "GITHUB_TOKEN"}}
        env.update(runtime["vars"])
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        _, version, _ = rec.run("compiler-version", [compiler, "--version"], cwd=build, env=env)
        check(version.decode().strip() == runtime["compiler_version"], "Changed compiler identity")

        def committed(path, label):
            check(not Path(path).is_absolute() and ".." not in Path(path).parts
                  and ":" not in path, "Unsafe committed path")
            _, data, _ = rec.run(label, ["git", "show", SOURCE_COMMIT + ":" + path],
                                cwd=repo, timeout=60)
            return data

        _, commit, _ = rec.run("source-commit", ["git", "rev-parse", SOURCE_COMMIT + "^{commit}"], cwd=repo)
        check(commit.decode().strip() == SOURCE_COMMIT, "Changed source commit resolution")
        _, tree, _ = rec.run("source-tree", ["git", "rev-parse", SOURCE_COMMIT + "^{tree}"], cwd=repo)
        result["source_tree"] = tree.decode().strip()
        check(result["source_tree"] == SOURCE_TREE, "Changed immutable source tree")
        manifest_raw = committed(ROOT + "geometry/source-manifest.json", "source-manifest")
        (rec.root / "source-manifest.json").write_bytes(manifest_raw)
        manifest = json.loads(manifest_raw)
        result["source_manifest"] = binding(rec.root / "source-manifest.json")
        check(manifest["kind"] == old_request["kind"]
              and manifest["repair_scope"] == old_request["repair_scope"]
              and manifest["theorems"] == GEOMETRY_THEOREMS, "Changed geometry scope")
        old_entries = old_request["modules"] + [old_request["contract"]]
        entries = manifest["modules"] + [manifest["contract"]]
        names = [x["module"] for x in entries]
        check(len(names) == 58 and len(set(names)) == 58
              and names == [x["module"] for x in old_entries]
              and names[-4:] == GEOMETRY_TARGETS, "Changed complete source module set/order")
        deps = names[:-4]
        common = old_request["imported_modules"]
        check(len(common) == 8 and set(common) <= set(deps), "Changed common object set")
        check(manifest["imported_modules"] == common
              and manifest["compiled_modules"] == old_request["compiled_modules"]
              and manifest["data"] == old_request["data"][:-1]
              and len(old_request["data"]) == len(manifest["data"]) + 1
              and old_request["data"][-1]["path"] == ROOT + "history/common-reuse.json",
              "Changed source partition or frozen common provenance data")
        for old, new in zip(old_entries, entries):
            check(old["module"] == new["module"] and old["path"] == new["path"],
                  "Changed source module/path correspondence")
            expected = (ROUTER if new["module"] == "RouterFinal" else
                        HEAVY if new["module"] == "HeavyMesh" else old)
            check(all(new[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
                  "Unreviewed source change: " + new["module"])
        check(manifest["contract"] == old_request["contract"], "Independent literal guard changed")

        with zipfile.ZipFile(io.BytesIO(archive)) as zf:
            members = zf.infolist()
            check(len(members) == len({x.filename for x in members}), "Duplicate archive member")
            by_name = {}
            for info in members:
                prior.safe_member_name(info.filename)
                check(((info.external_attr >> 16) & 0o170000) in (0, 0o040000, 0o100000),
                      "Nonregular archive member")
                by_name[info.filename] = info
            sums = {}
            for line in (old_dir / "SHA256SUMS").read_text().splitlines():
                sha, sep, name = line.partition("  ")
                prior.safe_member_name(name)
                check(sep and re.fullmatch("[a-f0-9]{64}", sha) and name not in sums,
                      "Invalid original digest index")
                sums[name] = sha

            def read(name):
                prior.safe_member_name(name)
                key = prior.PREFIX + name
                check(key in by_name and not by_name[key].is_dir(), "Missing archived member")
                check(0 <= by_name[key].file_size <= prior.MAX_MEMBER_BYTES, "Oversized archived member")
                data = zf.read(key)
                check(len(data) == by_name[key].file_size
                      and sums.get(name) == prior.digest(data), "Archived member digest mismatch")
                return data

            for i, (old, new) in enumerate(zip(old_entries, entries)):
                module = new["module"]
                check(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", module), "Nonflat geometry module")
                source = committed(new["path"], "source-" + str(i).zfill(3))
                prior.require_binding(source, new, "Patched committed source binding")
                source_tokens(source.decode(), new["path"])
                if module in deps:
                    old_source = read("objects/" + module + ".lean")
                    prior.require_binding(old_source, old, "Original dependency source binding")
                    check(source == old_source, "Changed reused dependency source/import bytes")
                path = build / (module + ".lean")
                path.write_bytes(source)
                result["sources"].append({"module": module, "path": new["path"], **binding(path)})
            for i, entry in enumerate(old_request["data"]):
                data = committed(entry["path"], "data-" + str(i).zfill(3))
                prior.require_binding(data, entry, "Changed immutable geometry data")
            for i, (filename, expected) in enumerate(old_request["harness_files"].items()):
                data = committed(ROOT + "harness/" + filename, "control-" + str(i).zfill(3))
                prior.require_binding(data, expected, "Changed committed verification control")

            old_objects = old_verdict["objects"]
            check(len(old_objects) == 54 and {x["module"] for x in old_objects} == set(deps),
                  "Wrong accepted original object coverage")
            object_map = {x["module"]: x for x in old_objects}
            expected_stages = []
            for module in common:
                expected_stages.append(("fresh_kernel_imported", module))
            for module in deps:
                if module not in common:
                    expected_stages.extend([("strict_compile", module), ("fresh_kernel", module)])
            stages = old_verdict["stages"]
            check([(x["kind"], x["module"]) for x in stages] == expected_stages,
                  "Original successful stage coverage/order mismatch")
            indices = [x["command_index"] for x in stages]
            check(len(indices) == len(set(indices)) and indices == sorted(indices),
                  "Original stage command indices not unique/ordered")
            accepted_commands = []
            for stage in stages:
                module = stage["module"]
                row = commands[stage["command_index"]]
                check(row["exit_code"] == 0 and stage["exit"] == 0
                      and not row.get("timed_out") and not row.get("launch_error"),
                      "Original successful stage lacks exit zero")
                compile_stage = stage["kind"] == "strict_compile"
                label = ("compile-" if compile_stage else
                         "kernel-imported-" if module in common else "kernel-") + module
                expected_cmd = ([old_runtime["compiler"], "-j1", "-DElab.async=false",
                                 "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
                                if compile_stage else [old_runtime["checker"], "--verbose", module])
                check(row["label"] == label and row["command"] == expected_cmd,
                      "Original successful command binding mismatch")
                combined = b""
                for channel in ("stdout", "stderr"):
                    stream = row[channel]
                    check(re.fullmatch(r"[0-9]{4}-[A-Za-z0-9_.-]+\." + channel, stream["path"]),
                          "Unsafe original stream path")
                    raw = read(stream["path"])
                    prior.require_binding(raw, stream, "Original successful stream binding")
                    (old_dir / stream["path"]).write_bytes(raw)
                    combined += raw
                check(not (DIAGNOSTIC if compile_stage else KERNEL_BAD).search(combined),
                      "Original accepted stage contains forbidden diagnostic")
                accepted_commands.append({"module": module, "kind": stage["kind"],
                                          "command_index": stage["command_index"]})
            copied = []
            for module in deps:
                obj = object_map[module]
                check(obj["mode"] == ("historical_object" if module in common else "strict_compile"),
                      "Original object mode mismatch")
                raw = read("objects/" + module + ".olean")
                prior.require_binding(raw, obj, "Original accepted object binding")
                for suffix in SUFFIXES:
                    member = "objects/" + module + suffix
                    if prior.PREFIX + member not in by_name:
                        continue
                    raw = read(member)
                    dest = build / (module + suffix)
                    dest.write_bytes(raw)
                    copied.append({"path": dest.name, **binding(dest)})
            check(all(not (build / (module + ".olean")).exists() for module in GEOMETRY_TARGETS),
                  "A failed or unaccepted target object was imported")
        result["inherited"] = {
            "modules": deps, "module_count": 54, "common_count": 8,
            "prior_strict_compile_count": 46, "prior_fresh_kernel_count": 54,
            "accepted_commands": accepted_commands, "copied_objects": copied,
            "scope": "Authenticated earlier successful stages, not relabelled current execution.",
        }

        def check_basis():
            for entry in copied:
                require_binding(build / entry["path"], entry)


        def run_isolation():
            isolation = result["isolation"]
            check(isolation["status"] == "not_started", "Isolation was already attempted")
            check([(s["kind"], s["module"]) for s in result["stages"]]
                  == [("strict_compile", "RouterFinal"), ("fresh_kernel", "RouterFinal")],
                  "Isolation requires the current RouterFinal strict/kernel pair")
            check([o["module"] for o in result["objects"]] == ["RouterFinal"],
                  "Unexpected original object acceptance before isolation")
            isolation["status"] = "running"
            isolation["started_at_utc"] = utc()
            heavy = (build / "HeavyMesh.lean").read_bytes()
            generated = derive_isolation_sources(heavy)
            isolated_names = [spec["module"] for spec, _ in generated]
            check(len(isolated_names) == len(set(isolated_names)) == 4
                  and set(isolated_names).isdisjoint(names), "Isolation module collision")
            for original in result["sources"]:
                original_raw = (build / (original["module"] + ".lean")).read_bytes()
                imports = re.findall(rb"(?m)^import ([A-Za-z_][A-Za-z0-9_]*)$", original_raw)
                check(set(isolated_names).isdisjoint(x.decode() for x in imports),
                      "An original source imports a diagnostic-only module")
            for spec, data in generated:
                name = spec["module"]
                src = build / (name + ".lean")
                check(not src.exists() and not any((build / (name + suffix)).exists() for suffix in SUFFIXES),
                      "Diagnostic source or object already exists")
                src.write_bytes(data)
                require_binding(src, spec)
                isolation["sources"].append({
                    "module": name, "filename": src.name, **binding(src),
                    "derivation": {"source_commit": SOURCE_COMMIT,
                                   "source_path": "lemmas/E128Session3kmy/Geometry/HeavyMesh.lean",
                                   "source_binding": HEAVY, "slice_start": spec["slice_start"],
                                   "slice_end": spec["slice_end"], "appended_utf8": spec["appended_utf8"]},
                })
            write_json(rec.root / "progress.json", result)
            for spec, _ in generated:
                name = spec["module"]
                src, obj = build / (name + ".lean"), build / (name + ".olean")
                isolation["current_module"] = name
                isolation["current_operation"] = "strict_compile"
                observed = observe_mathlib_private_object(runtime, rec, "precompile-" + name)
                check(observed["file"]["binding"] == result["mathlib_private_object"]["file"]["binding"],
                      "Mathlib private object changed before isolation compilation")
                isolation["private_object_receipts"].append(observed["receipt"])
                require_binding(src, spec)
                _, stdout, stderr = rec.run("compile-diagnostic-" + name,
                    [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", obj.name, src.name],
                    cwd=build, env=env, timeout=ISOLATION_TIMEOUT_SECONDS)
                check(not DIAGNOSTIC.search(stdout + stderr) and obj.is_file() and obj.stat().st_size > 0,
                      "Forbidden diagnostic compile output or absent object: " + name)
                isolation["stages"].append({"kind": "strict_compile", "module": name,
                                             "command_index": len(rec.commands) - 1, "exit": 0})
                compiled_object = {"module": name, "diagnostic_only": True, **binding(obj)}
                isolation["current_operation"] = "fresh_kernel"
                _, stdout, stderr = rec.run("kernel-diagnostic-" + name, [checker, "--verbose", name],
                                            cwd=build, env=env, timeout=ISOLATION_TIMEOUT_SECONDS)
                check(not KERNEL_BAD.search(stdout + stderr), "Forbidden diagnostic kernel output: " + name)
                require_binding(obj, compiled_object)
                require_binding(src, spec)
                isolation["objects"].append(compiled_object)
                isolation["stages"].append({"kind": "fresh_kernel", "module": name,
                                             "command_index": len(rec.commands) - 1, "exit": 0})
                check_basis()
                require_binding(build / "RouterFinal.olean", result["objects"][0])
                write_json(rec.root / "progress.json", result)
            check([(s["kind"], s["module"]) for s in isolation["stages"]]
                  == [(kind, name) for name in isolated_names for kind in ("strict_compile", "fresh_kernel")],
                  "Wrong exact diagnostic compile/kernel coverage")
            for source in isolation["sources"]:
                require_binding(build / source["filename"], source)
            for compiled in isolation["objects"]:
                require_binding(build / (compiled["module"] + ".olean"), compiled)
            for original in result["sources"]:
                require_binding(build / (original["module"] + ".lean"), original)
            isolation.update(status="passed", ended_at_utc=utc(), fresh_compile_count=4,
                             fresh_kernel_count=4, current_operation="completed")
            write_json(rec.root / "progress.json", result)

        for module in COMPILE_TARGETS:
            if module == "HeavyMesh":
                run_isolation()
            observed = observe_mathlib_private_object(runtime, rec, "precompile-" + module)
            check(observed["file"]["binding"] == result["mathlib_private_object"]["file"]["binding"],
                  "Mathlib private object changed before compilation")
            result["private_object_precompile_receipts"].append(observed["receipt"])
            src, obj = build / (module + ".lean"), build / (module + ".olean")
            _, stdout, stderr = rec.run("compile-" + module,
                [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", obj.name, src.name],
                cwd=build, env=env, timeout=1800)
            check(not DIAGNOSTIC.search(stdout + stderr) and obj.is_file() and obj.stat().st_size > 0,
                  "Forbidden compile diagnostic or absent object: " + module)
            result["stages"].append({"kind": "strict_compile", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            compiled_object = {"module": module, **binding(obj)}
            _, stdout, stderr = rec.run("kernel-" + module, [checker, "--verbose", module],
                                       cwd=build, env=env, timeout=1800)
            check(not KERNEL_BAD.search(stdout + stderr), "Forbidden kernel diagnostic: " + module)
            require_binding(obj, compiled_object)
            result["objects"].append(compiled_object)
            result["stages"].append({"kind": "fresh_kernel", "module": module,
                                      "command_index": len(rec.commands) - 1, "exit": 0})
            check_basis()
            write_json(rec.root / "progress.json", result)
        expected_stages = [(kind, module) for module in COMPILE_TARGETS
                           for kind in ("strict_compile", "fresh_kernel")]
        check([(s["kind"], s["module"]) for s in result["stages"]] == expected_stages,
              "Wrong exact two-module compile/kernel coverage")
        check(result["isolation"]["status"] == "passed", "Isolation diagnostics did not pass")
        checked_modules = deps + COMPILE_TARGETS
        check({spec["module"] for spec in ISOLATION_DERIVATIONS}.isdisjoint(checked_modules),
              "Original axiom audit would import a diagnostic-only module")
        check(len(checked_modules) == len(set(checked_modules)) == 56,
              "Wrong exact audit import coverage")
        check(set(GEOMETRY_TARGETS[2:]).isdisjoint(checked_modules),
              "Audit would import an uncompiled continuation")
        audit = build / "E128HeavyMeshProbeAxioms3kmy.lean"
        audit.write_text("".join("import " + m + "\n" for m in checked_modules) + "\n"
                         + "".join("#print axioms " + n + "\n" for n in AUDIT_THEOREMS))
        _, stdout, stderr = rec.run("named-axioms",
            [compiler, "-j1", "-DElab.async=false", "-DwarningAsError=true", audit.name],
            cwd=build, env=env, timeout=1800)
        check(not DIAGNOSTIC.search(stdout + stderr), "Forbidden axiom audit diagnostic")
        text = stdout.decode()
        actual_names = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)", text)
        check(actual_names == AUDIT_THEOREMS, "Missing, repeated or unexpected named axiom report")
        axioms = {}
        for name in AUDIT_THEOREMS:
            found = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
            if found:
                actual = {x.strip() for x in found.group(1).split(",") if x.strip()}
            else:
                check(re.search(r"'" + re.escape(name) + r"' does not depend on any axioms", text),
                      "Malformed axiom report")
                actual = set()
            check(actual <= {"propext", "Classical.choice", "Quot.sound"}, "Unapproved axiom")
            axioms[name] = sorted(actual)
        check_basis()
        for entry in result["objects"]:
            require_binding(build / (entry["module"] + ".olean"), entry)
        for entry in result["sources"]:
            require_binding(build / (entry["module"] + ".lean"), entry)
        for entry in result["isolation"]["sources"]:
            require_binding(build / entry["filename"], entry)
        for entry in result["isolation"]["objects"]:
            require_binding(build / (entry["module"] + ".olean"), entry)
        import resource
        previous_as = result["resident_memory_budget"]["unchanged_RLIMIT_AS"]
        check(resource.getrlimit(resource.RLIMIT_AS) == (previous_as["soft"], previous_as["hard"]),
              "Diagnostic changed inherited address-space limits")
        result.update(status="passed_targeted_probe", named_axioms=axioms,
                      fresh_compile_count=2, fresh_kernel_count=2, audit_modules=checked_modules,
                      interpretation="RouterFinal and HeavyMesh passed strict compilation and independent kernels "
                                     "under the sampled process-group RSS monitor. 54 dependency objects retain "
                                     "authenticated earlier successes. This diagnostic establishes no complete "
                                     "geometry, sparse-half donor or registered acceptance.")
    except Exception as error:
        if result["isolation"]["status"] == "running":
            result["isolation"].update(status="failed", ended_at_utc=utc())
        result.update(status="failed_targeted_probe", error=type(error).__name__ + ": " + str(error),
                      failure_kind="resource_environment_failure" if result["phase"] == "resource_environment"
                      else "private_object_environment_failure" if result["phase"] == "private_object_environment"
                      else "resident_memory_gate_failure" if rec.commands and rec.commands[-1].get("resource_gate_failed")
                      else "verification_failure")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed_targeted_probe":
        print(result["error"], file=sys.stderr, flush=True)
        return 1
    print("E128_BOUNDED_HEAVY_MESH_DIAGNOSTIC_PROBE_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

