#!/usr/bin/env python3
"""Compile only the six small pilot modules with explicit resource caps."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
MODULES = ["ThmAChecker", "Row6Checker", "Row6Compose", "Row6PilotData", "Row6PilotChildren", "Row6PilotParent"]
environment = dict(os.environ)
environment["LEAN_PATH"] = str(ROOT) + ":" + environment.get("LEAN_PATH", "")
receipts = []

for module in MODULES:
    source = ROOT / (module + ".lean")
    command = ["lean", "-j1", "-M2048", "-DwarningAsError=true", "-o", str(ROOT / (module + ".olean")), str(source)]
    stdout_path = ROOT / (module + ".stdout.txt")
    stderr_path = ROOT / (module + ".stderr.txt")
    started = time.monotonic()
    pid = os.fork()
    if pid == 0:
        os.setsid()
        os.chdir(ROOT)
        with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
            os.dup2(out.fileno(), 1)
            os.dup2(err.fileno(), 2)
            os.execvpe(command[0], command, environment)
        os._exit(127)
    timed_out = False
    while True:
        finished, status, usage = os.wait4(pid, os.WNOHANG)
        if finished:
            break
        if time.monotonic() - started > 50:
            timed_out = True
            os.killpg(pid, signal.SIGKILL)
            _, status, usage = os.wait4(pid, 0)
            break
        time.sleep(0.02)
    exit_status = os.waitstatus_to_exitcode(status)
    stdout, stderr = stdout_path.read_text(), stderr_path.read_text()
    elapsed = time.monotonic() - started
    raw = source.read_bytes()
    stripped = re.sub(r"/\-.*?\-/", "", raw.decode(), flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", stripped)
    record = {
        "module": module, "command": command, "resource_measurement": "os.wait4, Linux ru_maxrss in KiB",
        "cwd": str(ROOT), "source_sha256": hashlib.sha256(raw).hexdigest(),
        "source_bytes": len(raw), "exit_status": exit_status,
        "timeout_seconds": 50, "timed_out": timed_out,
        "elapsed_seconds": round(elapsed, 6), "peak_rss_kib": usage.ru_maxrss,
        "stdout": stdout, "stderr": stderr, "forbidden_tokens_outside_comments": forbidden,
    }
    receipts.append(record)
    print(json.dumps({key: record[key] for key in
          ("module", "exit_status", "elapsed_seconds", "peak_rss_kib", "stdout", "stderr")}), flush=True)
    if exit_status or timed_out or forbidden:
        break

all_output = "\n".join(row["stdout"] for row in receipts)
axiom_free = re.findall(r"'([^']+)' does not depend on any axioms", all_output)
axiom_dependencies = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", all_output, flags=re.S)
unexpected = sorted({a.strip() for _, dependencies in axiom_dependencies
                     for a in dependencies.split(",") if a.strip() not in {"propext", "Classical.choice", "Quot.sound"}})
passed = (len(receipts) == len(MODULES) and all(row["exit_status"] == 0 and not row["timed_out"]
          and not row["forbidden_tokens_outside_comments"] for row in receipts)
          and not unexpected and len(axiom_free) == 14)
source_files = [*map(lambda m: ROOT / (m + ".lean"), MODULES), ROOT / "generate_pilot.py", ROOT / "check_pilot.py"]
receipt = {
    "status": "PASS" if passed else "FAIL", "completed_utc": datetime.now(timezone.utc).isoformat(),
    "lean_version": subprocess.check_output(["lean", "--version"], env=environment, text=True).strip(),
    "resource_caps": {"lean_threads": 1, "lean_memory_limit_mib": 2048, "per_module_wall_timeout_seconds": 50},
    "imports_mathlib": False, "full_certificate_compiled": False,
    "full_named_ancestor_compiled": False, "root_completed": False,
    "source_files": {p.name: {"sha256": hashlib.sha256(p.read_bytes()).hexdigest(), "bytes": p.stat().st_size}
                     for p in source_files},
    "provenance_sha256": hashlib.sha256((ROOT / "pilot.provenance.json").read_bytes()).hexdigest(),
    "commands": receipts, "axiom_free_declarations": axiom_free,
    "axiom_dependency_reports": axiom_dependencies, "unexpected_axioms": unexpected,
    "scope": "Twelve exact source-derived subtree checks plus two generic composition lemmas. The separate parent module references imported opaque child theorem constants with concrete state arguments. No full-certificate, checker-soundness, or mathematical target proof is claimed.",
}
(ROOT / "pilot.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
raise SystemExit(0 if passed else 1)
