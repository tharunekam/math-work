#!/usr/bin/env python3
"""Bind the lex-private research check to its sources, output and actual exit status."""

import datetime as dt
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


base = Path(__file__).resolve().parent
script = base / "lex_private_check.py"
dependency = base / "skeptic_exhaustive.py"
result = base / "lex_private_results.json"
stdout = base / "lex_private.stdout.txt"
stderr = base / "lex_private.stderr.txt"
before = {p.name: digest(p) for p in (script, dependency)}
command = [sys.executable, str(script), "--max-n", "7", "--samples", "400",
           "--sample-max-n", "16", "--seed", "159041", "--out", str(result)]
started = dt.datetime.now(dt.timezone.utc).isoformat()
monotonic = time.monotonic()
with stdout.open("w") as out, stderr.open("w") as err:
    completed = subprocess.run(command, stdout=out, stderr=err, check=False)
after = {p.name: digest(p) for p in (script, dependency)}
receipt = {
    "status": "PASS" if completed.returncode == 0 and before == after else "FAIL",
    "kind": "finite_computational_research_check",
    "command_argv": command,
    "cwd": str(Path.cwd()),
    "python_version": sys.version,
    "started_at_utc": started,
    "completed_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
    "elapsed_seconds": time.monotonic() - monotonic,
    "exit_status": completed.returncode,
    "source_sha256_before": before,
    "source_sha256_after": after,
    "source_unchanged": before == after,
    "stdout_sha256": digest(stdout),
    "stdout_bytes": stdout.stat().st_size,
    "stderr_sha256": digest(stderr),
    "stderr_bytes": stderr.stat().st_size,
    "result_sha256": digest(result) if completed.returncode == 0 else None,
    "lean_execution": False,
    "official_checker_execution": False,
    "root_theorem_complete": False,
}
if completed.returncode == 0:
    data = json.loads(result.read_text())
    receipt["counts"] = data["counts"]
    receipt["counterexamples"] = list(data["first_counterexamples_to_stronger_candidates"])
(base / "lex_private_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
print(json.dumps(receipt, sort_keys=True))
raise SystemExit(completed.returncode if before == after else 1)
