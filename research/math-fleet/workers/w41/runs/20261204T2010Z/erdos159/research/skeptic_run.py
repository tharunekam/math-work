#!/usr/bin/env python3
"""Capture a reproducible receipt for the finite exchange checks."""

import datetime as dt
import hashlib
import json
from pathlib import Path
import platform
import subprocess
import sys
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


base = Path(__file__).resolve().parent
script = base / "skeptic_exhaustive.py"
output = base / "skeptic_exhaustive_results.json"
stdout_path = base / "skeptic_exhaustive.stdout.txt"
stderr_path = base / "skeptic_exhaustive.stderr.txt"
receipt_path = base / "skeptic_check_receipt.json"
command = [sys.executable, str(script), "--max-n", "7", "--out", str(output)]
source_before = digest(script)
started_at = dt.datetime.now(dt.UTC).isoformat()
started = time.monotonic()
run = subprocess.run(command, cwd=Path.cwd(), text=True, capture_output=True)
elapsed = time.monotonic() - started
completed_at = dt.datetime.now(dt.UTC).isoformat()
stdout_path.write_text(run.stdout)
stderr_path.write_text(run.stderr)
source_after = digest(script)
receipt = {
    "schema_version": 1,
    "kind": "finite_computational_research_check",
    "status": "PASS" if run.returncode == 0 and source_before == source_after else "FAIL",
    "command_argv": command,
    "cwd": str(Path.cwd()),
    "python_version": sys.version,
    "python_executable": sys.executable,
    "platform": platform.platform(),
    "started_at_utc": started_at,
    "completed_at_utc": completed_at,
    "elapsed_seconds": elapsed,
    "exit_status": run.returncode,
    "script_sha256_before": source_before,
    "script_sha256_after": source_after,
    "source_unchanged": source_before == source_after,
    "result_sha256": digest(output) if output.exists() else None,
    "stdout_sha256": digest(stdout_path),
    "stdout_bytes": stdout_path.stat().st_size,
    "stderr_sha256": digest(stderr_path),
    "stderr_bytes": stderr_path.stat().st_size,
    "notes_sha256": digest(base / "skeptic.md"),
    "lean_execution": False,
    "official_checker_execution": False,
    "root_theorem_complete": False,
    "scope": "Exact finite verification of supporting inequalities and counterexamples; no asymptotic inference from finite cases."
}
if run.returncode == 0:
    results = json.loads(output.read_text())
    receipt["labelled_graphs_checked"] = sum(row["graphs"] for row in results["statistics"].values())
    receipt["maximum_independent_sets_checked"] = sum(row["maximum_independent_sets"] for row in results["statistics"].values())
receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2))
sys.exit(0 if receipt["status"] == "PASS" else 1)
