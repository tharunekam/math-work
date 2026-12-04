#!/usr/bin/env python3
"""Focused resource-accounting controls; no full Lean run or source changes."""
from concurrent.futures import ThreadPoolExecutor
import contextlib
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
WORKSPACE = BASE.parent.parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


T = load("private_telemetry_control", BASE / "telemetry.py")
V = load("private_original_verify_control", BASE.parent / "verify.py")
original_sha = hashlib.sha256((BASE.parent / "verify.py").read_bytes()).hexdigest()
assert original_sha == "88cf2d8c64145eb7e2a767fc723ef441c5913c9a13af4f5bd4e8bd590c73c403"
FROZEN = copy.deepcopy(T.RESOURCE_POLICY)
MAP_FILE = WORKSPACE / "runtime/elan/toolchains/leanprover--lean4---v4.33.1/lib/lean/libleanshared.so"
assert MAP_FILE.stat().st_size >= 128 * 1024**2
map_before = (MAP_FILE.stat().st_size, MAP_FILE.stat().st_mtime_ns)
result = {"scope": "private_memory_resource_controls_only", "lean_checked": False,
          "tests": {}, "resource_policy": FROZEN}


def execute(name, mode="wait", patch=None, command=None, setup=False, in_thread=False):
    out = ROOT / name
    out.mkdir(exist_ok=False)
    label = ("setup-" if setup else "private_diagnostic-") + name
    meter = T.Instrumentation(V.invoke, out, compile_seconds=300, compile_prefix="private_diagnostic-")
    env = dict(os.environ)
    env.update(PATH=str(ROOT) + os.pathsep + env["PATH"], PRIVATE_CONTROL_MODE=mode,
               PRIVATE_CONTROL_FILE=str(MAP_FILE))
    command = command or ["lake", "env", "lean", "--json", "control.lean"]
    before = T.memory_counters
    if patch is not None:
        T.memory_counters = patch(before)
    try:
        with (out / "telemetry.log").open("w") as log, contextlib.redirect_stdout(log):
            if in_thread:
                with ThreadPoolExecutor(1) as pool:
                    code = pool.submit(meter, command, ROOT, out, label, env, 30).result()
            else:
                code = meter(command, ROOT, out, label, env, 30)
    finally:
        T.memory_counters = before
    rows = [json.loads(x) for x in (out / (label + ".resources.jsonl")).read_text().splitlines()]
    live = json.loads((out / (label + ".live.json")).read_text())
    for row in live["latest_snapshot"]["owned_processes"]:
        current = T.process_stat(row["pid"])
        assert current is None or current["state"] == "Z" or current["start_ticks"] != row["start_ticks"]
    return code, rows, live


T.RESOURCE_POLICY["aggregate_private_memory_ceiling_bytes"] = 48 * 1024**2
code, rows, live = execute("readonly-file", "file")
assert code == 0 and live["bounded_termination"] is None
assert max(x["driver_plus_owned_rss_bytes"] for x in rows) > 128 * 1024**2
private = [x["driver_plus_owned_private_memory_bytes"] for x in rows]
assert all(x is not None and x <= 48 * 1024**2 for x in private)
assert not any(x["memory_accounting_errors"] for x in rows)
assert (MAP_FILE.stat().st_size, MAP_FILE.stat().st_mtime_ns) == map_before
launch = live["registered_launches"][0]
assert "-M2048" in launch["executed_command"] and "-j1" in launch["executed_command"]
assert launch["resource_envelope"]["RLIMIT_AS"] is None and launch["resource_envelope"]["RLIMIT_DATA"] is None
result["tests"]["readonly_file_mapping_is_not_private_memory"] = {
    "passed": True, "exit_code": code, "test_private_limit_bytes": 48 * 1024**2,
    "mapped_bytes": 128 * 1024**2, "max_full_rss_bytes": max(x["driver_plus_owned_rss_bytes"] for x in rows),
    "max_private_memory_bytes": max(private), "file": str(MAP_FILE),
    "file_opened_read_only": True, "size_and_mtime_unchanged": True,
    "max_snapshot_seconds": max(x["snapshot_duration_seconds"] for x in rows)}

for mode in ("anonymous", "shmem"):
    code, rows, live = execute(mode, mode)
    assert code != 0 and live["bounded_termination"] == "OWNED_PRIVATE_MEMORY_CEILING"
    assert live["elapsed_seconds"] < 3
    result["tests"][mode + "_overbudget_termination"] = {
        "passed": True, "exit_code": code, "seconds": live["elapsed_seconds"],
        "test_private_limit_bytes": 48 * 1024**2,
        "max_private_memory_bytes": max(x["driver_plus_owned_private_memory_bytes"] or 0 for x in rows)}


def missing_counter(original):
    def parse(text, required):
        if "RssAnon" in required:
            raise ValueError("CONTROL: missing RssAnon")
        return original(text, required)
    return parse


code, rows, live = execute("missing-counter", patch=missing_counter)
assert code != 0 and live["bounded_termination"] == "OWNED_MEMORY_ACCOUNTING_UNAVAILABLE"
assert live["elapsed_seconds"] < 3 and any(x["memory_accounting_errors"] for x in rows)
result["tests"]["missing_live_counter_fails_closed"] = {
    "passed": True, "exit_code": code, "seconds": live["elapsed_seconds"]}


def reported_swap(original):
    def parse(text, required):
        data = original(text, required)
        if required == {"Swap"}:
            data["Swap"] = 64 * 1024**2
        return data
    return parse


code, rows, live = execute("reported-swap", patch=reported_swap)
assert code != 0 and live["bounded_termination"] == "OWNED_PRIVATE_MEMORY_CEILING"
assert any(p.get("mappings_swap_bytes") == 64 * 1024**2 and p.get("private_swap_bytes") == 0
           for row in rows for p in row["owned_processes"])
result["tests"]["reported_mapping_swap_counts_toward_budget"] = {
    "passed": True, "exit_code": code, "seconds": live["elapsed_seconds"],
    "counter_injection_only": True, "actual_swap_pressure_created": False,
    "injected_smaps_rollup_swap_bytes_per_live_process": 64 * 1024**2}

T.RESOURCE_POLICY.clear()
T.RESOURCE_POLICY.update(FROZEN)
old_tests = BASE.parent / "q7841-fast-diagnostic/telemetry-tests"
code, rows, live = execute("thread", command=[sys.executable, str(old_tests / "thread-parent.py")],
                           setup=True, in_thread=True)
assert code == 0 and max(len(x["owned_processes"]) for x in rows) >= 2
assert max(x["driver_plus_owned_private_memory_bytes"] or 0 for x in rows) > 64 * 1024**2
assert not any(x["memory_accounting_errors"] for x in rows)
result["tests"]["non_main_thread_descendants_remain_tracked"] = {
    "passed": True, "max_owned_processes": max(len(x["owned_processes"]) for x in rows),
    "max_snapshot_seconds": max(x["snapshot_duration_seconds"] for x in rows)}

code, rows, live = execute("reparent", command=[sys.executable, str(old_tests / "reparent.py")], setup=True)
assert code != 0 and live["bounded_termination"] == "OWNED_PROCESSES_REMAINED_AFTER_INVOCATION"
result["tests"]["reparented_session_child_remains_tracked"] = {"passed": True, "effective_exit": code}

for bad in ("VmSwap: 1 MB\n", "VmSwap: 1 kB\nVmSwap: 2 kB\n", "Other: 0 kB\n"):
    try:
        T.memory_counters(bad, {"VmSwap"})
        raise AssertionError("invalid counter unexpectedly accepted")
    except ValueError:
        pass
result["tests"]["invalid_duplicate_missing_counters_rejected"] = {"passed": True}

memory = {"MemTotal": 16 * 1024**3, "MemAvailable": 12 * 1024**3,
          "cgroups": [{"path": "test", "memory.max": "max", "memory.current": 16 * 1024**3,
                       "memory.events": {}}]}
assert T.pressure_reason(memory, memory) is None
low = copy.deepcopy(memory)
low["MemAvailable"] = 300 * 1024**2
assert T.pressure_reason(low, memory) == "HOST_AVAILABLE_MEMORY_RESERVE"
finite = copy.deepcopy(memory)
finite["cgroups"][0].update({"memory.max": 2 * 1024**3, "memory.current": 2 * 1024**3 - 64 * 1024**2,
                            "memory.stat": {"inactive_file": 0}})
assert T.pressure_reason(finite, memory) == "FINITE_CGROUP_MEMORY_RESERVE"
finite["cgroups"][0]["memory.stat"]["inactive_file"] = 1024**3
assert T.pressure_reason(finite, memory) is None
result["tests"]["host_and_finite_cgroup_guards_unchanged"] = {"passed": True}
assert T.RESOURCE_POLICY == FROZEN
assert hashlib.sha256((BASE.parent / "verify.py").read_bytes()).hexdigest() == original_sha
result.update(status="PASSED", at_utc=datetime.now(timezone.utc).isoformat(),
              canonical_engine_sha256=original_sha,
              telemetry_sha256=hashlib.sha256((BASE / "telemetry.py").read_bytes()).hexdigest(),
              kernel_documentation="https://kernel.org/doc/html/v6.9/filesystems/proc.html")
(ROOT / "review.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
