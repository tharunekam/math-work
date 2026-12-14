#!/usr/bin/env python3
"""Targeted diagnostic continuation, never full Fin10 or registered acceptance.

Import exactly 54 authenticated successful objects from one failed geometry run.
Compile and independently kernel-check RouterFinal and one finite-row prototype.
The prototype closes four rows; its 186-row assembly still assumes the remaining 182.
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

SOURCE_COMMIT = "530855b421b0661541195e5502c9aa3a6dbae427"
SOURCE_TREE = "abe8b5d2c788c4baea69597096a07fd43d00e968"
READER_BLOB = "75deb3b5d91380597d2ad9462f584ed6d47f0632"
ROOT = "verification/erdos128/session-3kmy/"
GEOMETRY_TARGETS = ["RouterFinal", "HeavyMesh", "OriginalSparseMesh", "GeometryContracts3kmy"]
COMPILE_TARGETS = ["RouterFinal", "FiniteLinksPrototype3kmy"]
AUDIT_THEOREMS = [
    "W160RouterFinal.finish",
    "E128FiniteLinksPrototype3kmy.links_cons_of_members",
    "E128FiniteLinksPrototype3kmy.links_append",
    "E128FiniteLinksPrototype3kmy.links_map_cons",
    "E128FiniteLinksPrototype3kmy.members_of_columns",
    "E128FiniteLinksPrototype3kmy.child858_linked",
    "E128FiniteLinksPrototype3kmy.out878_prefixed_children",
    "E128FiniteLinksPrototype3kmy.branch878_from_remaining_children",
]
PROTOTYPE = {
    "module": "FiniteLinksPrototype3kmy",
    "path": "lemmas/E128Session3kmy/Prototypes/FiniteLinksPrototype3kmy.lean",
    "bytes": 10382,
    "sha256": "c24180ad1b873ace33a04b9fd34dbe9b59537a906bcd273388e475e191faacdd",
    "git_blob": "e66c768eeac7ee1b20f38cd36caf847456d0516d",
}
PROTOTYPE_IMPORTS = ["RouterFinal", "FaceLayer8Part00"]
PROTOTYPE_SCOPE = {
    "closed_representative_child": 858,
    "closed_representative_rows": 4,
    "conditional_branch": 878,
    "conditional_branch_rows": 186,
    "remaining_child_hypotheses": [860, 862, 863, 865],
    "rows_under_remaining_hypotheses": 182,
    "unconditional_186_row_certificate": False,
    "original_HeavyMesh_replacement": False,
}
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
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "boundary_declaration": "members_of_columns",
        "bytes": 3150,
        "end_marker_utf8": "  exact List.mem_ofFn.mpr \u27e8columns i, (hcolumns i).trans hi\u27e9\n",
        "git_blob": "e8d39e68d4ecee1185d6b647399f52f64fbaeb86",
        "module": "E128FiniteHelpersProbe3kmy",
        "sha256": "f463668518f957de714eee476eb73cb82e91b3f0c957cc7ddca90a05de595f0c",
        "slice_end": 3116,
        "slice_start": 0,
        "start_marker_utf8": "theorem members_of_columns "
    },
    {
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "boundary_declaration": "archived436_eq",
        "bytes": 3356,
        "end_marker_utf8": "  rfl\n",
        "git_blob": "9d1732a066e36a4c62ee8e83f75b0a4fb0b4c877",
        "module": "E128FiniteArchive436Probe3kmy",
        "sha256": "d2da8a7a7b966d5bb08754fdef73b46b3ab04b65d566a2ca8d947d701a19f178",
        "slice_end": 3322,
        "slice_start": 0,
        "start_marker_utf8": "private theorem archived436_eq :\n"
    },
    {
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "boundary_declaration": "row000_members",
        "bytes": 3747,
        "end_marker_utf8": "  fin_cases i <;> rfl\n",
        "git_blob": "c38ff7dd360e214d5c2568dcbb09987d71c6f0f0",
        "module": "E128FiniteRow000Probe3kmy",
        "sha256": "31ffc30eb23add523982c750f2d5f09496391f8906d3b06ecc4944cf45fb90eb",
        "slice_end": 3713,
        "slice_start": 0,
        "start_marker_utf8": "private theorem row000_members :\n"
    },
    {
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "boundary_declaration": "child858_linked",
        "bytes": 8038,
        "end_marker_utf8": "        (links_cons_of_members archived row003_members rfl)))\n",
        "git_blob": "3a69cc2f080171ffd6bc4582e5eff94776dd67ee",
        "module": "E128FiniteChild858Probe3kmy",
        "sha256": "826c25dc17e5053ab1d6714064917fe734ce5f514bb6752543ec9fd2580bb00b",
        "slice_end": 8004,
        "slice_start": 0,
        "start_marker_utf8": "theorem child858_linked :\n"
    },
    {
        "module": "E128FiniteOfFnFiveProbe3kmy",
        "boundary_declaration": "list_ofFn_five",
        "slice_start": 0,
        "slice_end": 8324,
        "start_marker_utf8": "private theorem list_ofFn_five ",
        "end_marker_utf8": "  simp only [List.ofFn_cons, List.ofFn_zero]\n",
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "bytes": 8358,
        "sha256": "a558b11a35c6a18b88b7f7305203067a870258232aea5b70c23534357c1e2a53",
        "git_blob": "76e6dc3e4251e09f43926c619f5e9af0369e0097"
    },
    {
        "module": "E128FiniteChildren878Probe3kmy",
        "boundary_declaration": "children878_list",
        "slice_start": 0,
        "slice_end": 8493,
        "start_marker_utf8": "private theorem children878_list :\n",
        "end_marker_utf8": "  exact list_ofFn_five out858 out860 out862 out863 out865\n",
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "bytes": 8527,
        "sha256": "ad026b306000df543e8569d5d30a17c3cb6158120da1306dcac85bc449bac29f",
        "git_blob": "bd7bd7502e7ab21f910c17ff53c61e1c8aa09624"
    },
    {
        "module": "E128FiniteParent878Probe3kmy",
        "boundary_declaration": "out878_prefixed_children",
        "slice_start": 0,
        "slice_end": 9412,
        "start_marker_utf8": "theorem out878_prefixed_children :\n",
        "end_marker_utf8": "  simp only [List.map_append, List.map_map, Function.comp_def]\n",
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "bytes": 9446,
        "sha256": "8f238d7826c54bdcac4195b2cfc12f4d6359cb40196a36678ba93b0351e25078",
        "git_blob": "03bf9dca8b7d0fe1999c29e38f45a2102e2fcfdd"
    },
    {
        "module": "E128FiniteKeys878Probe3kmy",
        "boundary_declaration": "keys878_children",
        "slice_start": 0,
        "slice_end": 9526,
        "start_marker_utf8": "private theorem keys878_children :\n",
        "end_marker_utf8": "  rfl\n",
        "appended_utf8": "\nend E128FiniteLinksPrototype3kmy\n",
        "bytes": 9560,
        "sha256": "ebbfce5b84e7f485e4e9e2516b8da6c12b0f0f676cc1604697a1138b07e61538",
        "git_blob": "ef4c7dd061c532ae21345fb8e0fed1155f3d9df7"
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

def derive_isolation_sources(prototype):
    """Exact prefixes from one immutable source; none substitutes for that source."""
    prior.require_binding(prototype, PROTOTYPE, "Original prototype bytes changed before isolation")
    result = []
    previous_end = -1
    for spec in ISOLATION_DERIVATIONS:
        start = spec["start_marker_utf8"].encode()
        end_marker = spec["end_marker_utf8"].encode()
        check(prototype.count(start) == 1, "Ambiguous immutable prototype declaration boundary")
        start_offset = prototype.index(start)
        end = prototype.index(end_marker, start_offset) + len(end_marker)
        suffix = b"\nend E128FiniteLinksPrototype3kmy\n"
        check(spec["slice_start"] == 0 and spec["slice_end"] == end and end > previous_end
              and spec["appended_utf8"].encode() == suffix,
              "Changed or nonnested prototype prefix derivation")
        previous_end = end
        source = prototype[:end] + suffix
        prior.require_binding(source, spec, "Generated prototype prefix binding changed")
        code = source_tokens(source.decode(), spec["module"] + ".lean")
        imports = [item for line in re.findall(r"(?m)^import[ \t]+([^\n]+)$", code)
                   for item in line.split()]
        check(imports == PROTOTYPE_IMPORTS, "Prototype prefix has changed imports")
        result.append((spec, source))
    check(len(result) == 8, "Wrong exact prototype prefix coverage")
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
        "kind": "RSS_BOUNDED_FINITE_ROW_PROTOTYPE_DIAGNOSTIC",
        "status": "running", "phase": "resource_environment", "started_at_utc": utc(),
        "session_id": "sess-20261214-0602-3kmy",
        "source_commit": args.source_commit,
        "github_run": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "github_sha": os.environ.get("GITHUB_SHA"),
        "registered_stock_verdict": None, "full_donor_acceptance": None,
        "scope": "54 authenticated prior objects; fresh RouterFinal and finite-row prototype compiler/kernel gates; "
                 "eight exact named axiom audits. The prototype closes four rows and retains 182 rows as four "
                 "explicit child hypotheses in its conditional 186-row assembly. HeavyMesh, OriginalSparseMesh "
                 "and GeometryContracts3kmy are not compiled here. No full geometry, donor or registered acceptance.",
        "prototype_mathematical_scope": PROTOTYPE_SCOPE,
        "targets": COMPILE_TARGETS, "geometry_source_tail": GEOMETRY_TARGETS, "stages": [], "sources": [], "objects": [],
        "isolation": {
            "status": "not_started", "sources": [], "stages": [], "objects": [],
            "private_object_receipts": [], "per_command_timeout_seconds": ISOLATION_TIMEOUT_SECONDS,
            "scope": "Eight exact standalone prefixes ending after the generic helpers, first archive equality, "
                     "first membership, closed four-row theorem, and each of the four declarations preceding "
                     "the final conditional assembly. Their stages and objects are "
                     "diagnostic-only; no original source or named audit imports them. The original complete "
                     "prototype strict/kernel/eight-axiom gate remains separately required.",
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

        # This separately pinned source is not a geometry replacement or a prefix probe.
        check(PROTOTYPE["module"] not in names, "Prototype collides with an original geometry module")
        prototype_raw = committed(PROTOTYPE["path"], "prototype-source")
        prior.require_binding(prototype_raw, PROTOTYPE, "Changed committed finite-row prototype")
        prototype_code = source_tokens(prototype_raw.decode(), PROTOTYPE["path"])
        imports = [item for line in re.findall(r"(?m)^import[ \t]+([^\n]+)$", prototype_code)
                   for item in line.split()]
        check(imports == PROTOTYPE_IMPORTS and set(imports) <= set(deps + ["RouterFinal"]),
              "Changed or unavailable prototype imports")
        for entry in result["sources"]:
            original_code = source_tokens((build / (entry["module"] + ".lean")).read_text(), entry["path"])
            original_imports = [item for line in re.findall(r"(?m)^import[ \t]+([^\n]+)$", original_code)
                                for item in line.split()]
            check(PROTOTYPE["module"] not in original_imports, "Original source imports a prototype")
        check(all(not (build / (PROTOTYPE["module"] + suffix)).exists() for suffix in SUFFIXES),
              "Unaccepted prototype object already exists")
        prototype_path = build / (PROTOTYPE["module"] + ".lean")
        prototype_path.write_bytes(prototype_raw)
        result["prototype_source"] = {**PROTOTYPE, "imports": imports}
        result["sources"].append({"module": PROTOTYPE["module"], "path": PROTOTYPE["path"],
                                  **binding(prototype_path)})
        check(len(result["sources"]) == 59, "Wrong original-plus-prototype source coverage")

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
            prototype = (build / (PROTOTYPE["module"] + ".lean")).read_bytes()
            generated = derive_isolation_sources(prototype)
            isolated_names = [spec["module"] for spec, _ in generated]
            check(len(isolated_names) == len(set(isolated_names)) == 8
                  and set(isolated_names).isdisjoint(entry["module"] for entry in result["sources"]), "Isolation module collision")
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
                                   "source_path": PROTOTYPE["path"],
                                   "source_binding": {key: PROTOTYPE[key] for key in ("bytes", "sha256", "git_blob")},
                                   "boundary_declaration": spec["boundary_declaration"],
                                   "slice_start": spec["slice_start"],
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
            isolation.update(status="passed", ended_at_utc=utc(), fresh_compile_count=8,
                             fresh_kernel_count=8, current_operation="completed")
            write_json(rec.root / "progress.json", result)

        for module in COMPILE_TARGETS:
            if module == PROTOTYPE["module"]:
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
        check(result["isolation"]["status"] == "passed", "Prototype isolation diagnostics did not pass")
        checked_modules = deps + COMPILE_TARGETS
        check({spec["module"] for spec in ISOLATION_DERIVATIONS}.isdisjoint(checked_modules),
              "Original named audit would import a diagnostic-only prefix")
        check(len(checked_modules) == len(set(checked_modules)) == 56,
              "Wrong exact audit import coverage")
        check(set(GEOMETRY_TARGETS[1:]).isdisjoint(checked_modules),
              "Audit would import an uncompiled continuation")
        audit = build / "E128FiniteLinksPrototypeAxioms3kmy.lean"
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
        check(all(not (build / (module + ".olean")).exists() for module in GEOMETRY_TARGETS[1:]),
              "An uncompiled original continuation object appeared")
        result.update(status="passed_finite_row_prototype_diagnostic", named_axioms=axioms,
                      fresh_compile_count=2, fresh_kernel_count=2, audit_modules=checked_modules,
                      interpretation="RouterFinal and the exact finite-row prototype passed strict compilation, "
                                     "independent kernels and eight named axiom audits under the unchanged sampled "
                                     "RSS monitor. Four representative rows are closed; the conditional 186-row "
                                     "assembly retains its four explicit hypotheses covering 182 other rows. The "
                                     "54 dependency successes are inherited and authenticated. This diagnostic "
                                     "does not accept HeavyMesh, a complete donor, or the registered problem.")
    except Exception as error:
        if result["isolation"]["status"] == "running":
            result["isolation"].update(status="failed", ended_at_utc=utc())
        result.update(status="failed_finite_row_prototype_diagnostic", error=type(error).__name__ + ": " + str(error),
                      failure_kind="resource_environment_failure" if result["phase"] == "resource_environment"
                      else "private_object_environment_failure" if result["phase"] == "private_object_environment"
                      else "resident_memory_gate_failure" if rec.commands and rec.commands[-1].get("resource_gate_failed")
                      else "verification_failure")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    if result["status"] != "passed_finite_row_prototype_diagnostic":
        print(result["error"], file=sys.stderr, flush=True)
        return 1
    print("E128_BOUNDED_FINITE_ROW_PROTOTYPE_DIAGNOSTIC_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

