#!/usr/bin/env python3
"""Engineering-only watchdog tests. These do not execute Lean or validate a proof."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import signal
import sys
import tempfile
import types
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(WORK / "fin10-coordination/verification/erdos128/session-3kmy/harness"))
sys.path.insert(0, str(WORK / "fin10-runs/49227921378/diagnostic-receipts/control/verification/erdos128/session-3kmy/diagnostics"))
spec = importlib.util.spec_from_file_location("heavy_rss_guard_test_target", ROOT / "probe_heavy_mesh.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

TEST_ROOT = Path(tempfile.mkdtemp(prefix="engineering-tests-", dir=ROOT))
RESULTS = []
ORIGINAL_AS = resource.getrlimit(resource.RLIMIT_AS)


def run_python(name, code, *, cls=None, budget=256 * 1024**2, required=True, timeout=3):
    rec = (cls or mod.Recorder)(TEST_ROOT / name)
    rec.rss_budget_bytes = budget
    rec.grace_seconds = 0.25
    error = None
    try:
        rec.run_monitored(name, [sys.executable, "-c", code], cwd=TEST_ROOT,
                          required=required, timeout=timeout)
    except Exception as exc:
        error = type(exc).__name__ + ": " + str(exc)
    assert len(rec.commands) == 1
    command = rec.commands[0]
    monitor = json.loads((rec.root / command["rss_monitor"]["path"]).read_bytes())
    for channel in ("stdout", "stderr", "rss_monitor"):
        mod.require_binding(rec.root / command[channel]["path"], command[channel])
    mod.require_binding(rec.root / monitor["samples"]["path"], monitor["samples"])
    assert command["command"] == [sys.executable, "-c", code]
    assert command["timeout_seconds"] == timeout
    assert resource.getrlimit(resource.RLIMIT_AS) == ORIGINAL_AS
    assert monitor.get("owned_leader_reaped"), monitor
    for sent in monitor["termination_signals"]:
        if "group" in sent:
            assert sent["group"] == monitor["leader"]["pid"]
            assert sent["group"] > 1
            assert sent["group"] not in {os.getpgrp(), os.getsid(0)}
            assert sent["anchor_starttime_ticks"] == monitor["leader"]["starttime_ticks"]
            assert "WNOWAIT" in sent["anchor"]
    return rec, command, monitor, error


def add(name, rec=None, **detail):
    row = {"case": name, "passed": True, **detail}
    if rec is not None:
        row["evidence_directory"] = rec.root.relative_to(ROOT).as_posix()
        row["command_record"] = mod.binding(rec.root / "commands.json")
    RESULTS.append(row)


def assert_child_not_live(rec, command):
    output = (rec.root / command["stdout"]["path"]).read_text()
    pid = int(next(line.split()[1] for line in output.splitlines() if line.startswith("CHILD ")))
    try:
        row = mod.Recorder.process_info(pid)
    except (FileNotFoundError, ProcessLookupError):
        return {"pid": pid, "observed": "absent"}
    assert row["state"] in {"Z", "X"}, row
    return {"pid": pid, "observed": row["state"],
            "interpretation": "No live process; reparented zombie is outside this parent's wait ownership."}


code = "import sys,time; print('exact stdout',flush=True); print('exact stderr',file=sys.stderr,flush=True); time.sleep(0.3)"
rec, command, monitor, error = run_python("below-budget-success", code)
assert error is None and command["exit_code"] == 0 and not command["resource_gate_failed"]
assert monitor["gate_passed"] and monitor["positive_live_sample_count"] > 0
assert (rec.root / command["stdout"]["path"]).read_bytes() == b"exact stdout\n"
assert (rec.root / command["stderr"]["path"]).read_bytes() == b"exact stderr\n"
add("below-budget-success", rec, positive_live_samples=monitor["positive_live_sample_count"])

code = """import signal,sys,time
def stop(sig,frame):
    print('TERM_HANDLER_EXIT_ZERO',flush=True)
    sys.exit(0)
signal.signal(signal.SIGTERM,stop)
data=bytearray(48*1024*1024)
print('ALLOCATED',flush=True)
time.sleep(10)
"""
rec, command, monitor, error = run_python("threshold-exit-zero-rejected", code,
                                         budget=24 * 1024**2, required=False)
assert error and monitor["threshold_breached"] and not monitor["gate_passed"]
assert command["exit_code"] == 0 and command["resource_gate_failed"]
assert b"TERM_HANDLER_EXIT_ZERO" in (rec.root / command["stdout"]["path"]).read_bytes()
add("threshold-exit-zero-rejected", rec, error=error,
    peak_sampled_group_rss_bytes=monitor["peak_sampled_group_rss_bytes"],
    eventual_exit_code=command["exit_code"], required_false_does_not_bypass_gate=True)


class PersistentReadFailure(mod.Recorder):
    reads = 0
    broken = False

    @staticmethod
    def process_info(pid):
        if PersistentReadFailure.broken:
            raise PermissionError("ENGINEERING_TEST_INJECTED_PERSISTENT_PROC_READ_FAILURE")
        return mod.Recorder.process_info(pid)

    @classmethod
    def group_snapshot(cls, group, leader_start):
        cls.reads += 1
        if cls.reads >= 6:
            cls.broken = True
            raise PermissionError("ENGINEERING_TEST_INJECTED_PERSISTENT_PROC_READ_FAILURE")
        return super().group_snapshot(group, leader_start)


fork_code = """import subprocess,sys,time
child=subprocess.Popen([sys.executable,'-c','import time; time.sleep(10)'])
print('CHILD',child.pid,flush=True)
time.sleep(10)
"""
rec, command, monitor, error = run_python("persistent-read-failure-cleans-group", fork_code,
                                         cls=PersistentReadFailure, required=False)
assert error and command["resource_gate_failed"]
assert "INJECTED_PERSISTENT_PROC_READ_FAILURE" in monitor["monitor_failure"]
assert any(x.get("signal") == signal.SIGKILL for x in monitor["termination_signals"])
assert monitor.get("cleanup_failure")
assert PersistentReadFailure.broken
try:
    PersistentReadFailure.process_info(os.getpid())
except PermissionError:
    pass
else:
    raise AssertionError("Injected persistent single-process observations still worked")
observed = assert_child_not_live(rec, command)
add("persistent-read-failure-cleans-group", rec, error=error, child_after_cleanup=observed,
    both_group_and_individual_process_observations_fail=True,
    interpretation="The test injects an observation failure. Failure stays permanent; WNOWAIT ownership safely terminates the whole group.")

code = """import subprocess,sys,time
child=subprocess.Popen([sys.executable,'-c','import time; time.sleep(10)'])
print('CHILD',child.pid,flush=True)
time.sleep(0.25)
"""
rec, command, monitor, error = run_python("live-child-after-leader-exit-rejected", code, required=False)
assert error and command["exit_code"] == 0 and monitor["orphaned_live_members"]
assert command["resource_gate_failed"] and not monitor["gate_passed"]
observed = assert_child_not_live(rec, command)
add("live-child-after-leader-exit-rejected", rec, error=error, child_after_cleanup=observed)


class EmptySnapshots(mod.Recorder):
    @classmethod
    def group_snapshot(cls, group, leader_start):
        return []


rec, command, monitor, error = run_python("empty-snapshots-rejected", "import time;time.sleep(0.2)",
                                         cls=EmptySnapshots, required=False)
assert error and command["exit_code"] == 0 and monitor["positive_live_sample_count"] == 0
assert not monitor["gate_passed"] and "No positive" in monitor["monitor_failure"]
add("empty-snapshots-rejected", rec, error=error, injected_observations=True)


class ZombieSnapshots(mod.Recorder):
    @classmethod
    def group_snapshot(cls, group, leader_start):
        return [{**row, "state": "Z", "rss_bytes": 0}
                for row in super().group_snapshot(group, leader_start)]


rec, command, monitor, error = run_python("zombie-only-snapshots-rejected", "import time;time.sleep(0.2)",
                                         cls=ZombieSnapshots, required=False)
assert error and command["exit_code"] == 0 and monitor["positive_live_sample_count"] == 0
assert not monitor["gate_passed"]
add("zombie-only-snapshots-rejected", rec, error=error, injected_observations=True)

rec = mod.Recorder(TEST_ROOT / "null-budget-no-launch")
with patch.object(mod.subprocess, "Popen", side_effect=AssertionError("A process must not launch")):
    try:
        rec.run_monitored("no-launch", [sys.executable, "-c", "raise AssertionError"], cwd=TEST_ROOT)
    except ValueError as exc:
        assert "budget" in str(exc)
    else:
        raise AssertionError("Null budget was accepted")
assert rec.commands == []
add("null-budget-no-launch", attempted_process_count=0)

# Signal identity guards are checked without sending any signal. Successful actual
# group termination is already exercised above against held, owned child groups.
signal_cases = []
for name, proc, group in (
        ("unsafe-one", types.SimpleNamespace(pid=1, returncode=None), 1),
        ("own-process-group", types.SimpleNamespace(pid=os.getpgrp(), returncode=None), os.getpgrp()),
        ("mismatched-group", types.SimpleNamespace(pid=987654, returncode=None), 987655),
        ("already-reaped", types.SimpleNamespace(pid=987654, returncode=0), 987654)):
    with patch.object(mod.os, "killpg", side_effect=AssertionError("Unsafe signal attempted")):
        try:
            mod.Recorder.signal_owned_group(proc, group, 1234, signal.SIGTERM)
        except ValueError:
            signal_cases.append(name)
        else:
            raise AssertionError(name)
with patch.object(mod.os, "waitid", side_effect=ChildProcessError("No longer an owned waitable child")), \
     patch.object(mod.os, "killpg", side_effect=AssertionError("Lost-anchor signal attempted")):
    try:
        mod.Recorder.signal_owned_group(types.SimpleNamespace(pid=987654, returncode=None),
                                       987654, 1234, signal.SIGTERM)
    except ChildProcessError:
        signal_cases.append("lost-waitable-child-anchor")
    else:
        raise AssertionError("Lost child identity accepted")
add("signal-identity-refusals", cases=signal_cases, actual_signals_sent=0)

rec, command, monitor, error = run_python("timeout-is-enforced", "import time;time.sleep(10)", timeout=0.2)
assert error and command["timed_out"] and command["exit_code"] != 0
add("timeout-is-enforced", rec, error=error, timeout_seconds=command["timeout_seconds"])

# The exact file observer is tested on explicitly synthetic local file bytes.
rec = mod.Recorder(TEST_ROOT / "private-object-observation")
formal = TEST_ROOT / "synthetic-formal"
private = formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Normed/Module/Multilinear/Basic.olean.private"
private.parent.mkdir(parents=True)
private.write_bytes(b"ENGINEERING_TEST_ONLY_NOT_A_LEAN_OBJECT\n")
observed = mod.observe_mathlib_private_object({"formal_directory": str(formal)}, rec, "present")
assert observed["file"]["exists"] and observed["file"]["readable"]
assert observed["file"]["binding"] == mod.binding(private)
private.unlink()
try:
    mod.observe_mathlib_private_object({"formal_directory": str(formal)}, rec, "absent")
except ValueError:
    missing = json.loads((rec.root / "absent-mathlib-private-object.json").read_bytes())
    assert not missing["exists"] and not missing["readable"]
else:
    raise AssertionError("Absent private file did not fail")
add("private-object-observation", synthetic_fixture=True,
    evidence_directory=rec.root.relative_to(ROOT).as_posix(), missing_file_receipt_written_before_failure=True)

null_report = {
    "kind": "E128_HEAVY_MESH_RSS_RESOURCE_REPORT", "schema_version": 1,
    "fraction": [3, 5], "status": "unusable_missing_cgroup_bounds",
    "proposed_RSS_budget_bytes": None,
    "observation_errors": ["ENGINEERING_TEST_INJECTED_UNUSABLE_MEMORY_OBSERVATION"],
}
report_input = TEST_ROOT / "synthetic-unusable-resource-report.json"
mod.write_json(report_input, null_report)
output = TEST_ROOT / "main-null-resource-environment"
with patch.object(mod, "resource_snapshot", return_value=null_report), \
     patch.object(mod.subprocess, "Popen", side_effect=AssertionError("A process must not launch")), \
     patch.object(sys, "argv", [str(ROOT / "probe_heavy_mesh.py"), "--repository", str(TEST_ROOT),
                               "--source-commit", mod.SOURCE_COMMIT, "--runtime", str(TEST_ROOT / "unread-runtime.json"),
                               "--output", str(output), "--resource-report", str(report_input)]):
    code = mod.main()
assert code == 1
verdict = json.loads((output / "verdict.json").read_bytes())
assert verdict["failure_kind"] == "resource_environment_failure"
assert verdict["stages"] == verdict["sources"] == verdict["objects"] == []
assert not (output / "commands.json").exists()
add("main-null-resource-report-no-launch", synthetic_observation=True, attempted_process_count=0,
    evidence_directory=output.relative_to(ROOT).as_posix(), failure_kind=verdict["failure_kind"])

assert resource.getrlimit(resource.RLIMIT_AS) == ORIGINAL_AS
report = {
    "schema_version": 1,
    "kind": "ENGINEERING_ONLY_SAMPLED_RSS_GUARD_TESTS",
    "session_id": "sess-20261214-0602-3kmy",
    "status": "passed",
    "helper": mod.binding(ROOT / "probe_heavy_mesh.py"),
    "test_script": mod.binding(Path(__file__)),
    "test_directory": TEST_ROOT.relative_to(ROOT).as_posix(),
    "case_count": len(RESULTS),
    "cases": RESULTS,
    "RLIMIT_AS_before": ORIGINAL_AS,
    "RLIMIT_AS_after": resource.getrlimit(resource.RLIMIT_AS),
    "proof_execution_count": 0,
    "scope": "Local Python subprocess and synthetic environment tests only; no Lean theorem or hosted runtime acceptance.",
}
mod.write_json(ROOT / "rss-guard-test-review.json", report)
print(json.dumps({"status": report["status"], "case_count": len(RESULTS),
                  "evidence": str(TEST_ROOT), "helper": report["helper"]}, sort_keys=True))
