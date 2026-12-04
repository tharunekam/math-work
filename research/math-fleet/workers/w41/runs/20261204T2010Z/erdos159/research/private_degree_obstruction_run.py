#!/usr/bin/env python3
"""Capture a complete process receipt for the exact bounded trim checker."""

import datetime as dt
import hashlib
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sources = [root / "private_degree_obstruction_check.py", Path(__file__).resolve()]
before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
command = [sys.executable, str(root / "private_degree_obstruction_check.py"),
           "--out", str(root / "private_degree_obstruction_results.json")]
started = dt.datetime.now(dt.timezone.utc).isoformat()
run = subprocess.run(command, cwd=root, capture_output=True)
finished = dt.datetime.now(dt.timezone.utc).isoformat()
(root / "private_degree_obstruction_stdout.log").write_bytes(run.stdout)
(root / "private_degree_obstruction_stderr.log").write_bytes(run.stderr)
after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
out = root / "private_degree_obstruction_results.json"
receipt = {"status": "PASS" if run.returncode == 0 and before == after else "FAIL",
           "command_argv": command, "cwd": str(root), "python_version": sys.version,
           "started_at_utc": started, "finished_at_utc": finished, "exit_status": run.returncode,
           "source_sha256_before": before, "source_sha256_after": after,
           "source_unchanged": before == after, "stdout_sha256": hashlib.sha256(run.stdout).hexdigest(),
           "stderr_sha256": hashlib.sha256(run.stderr).hexdigest(),
           "result_sha256": hashlib.sha256(out.read_bytes()).hexdigest() if out.exists() else None,
           "stdout_file": "private_degree_obstruction_stdout.log", "stderr_file": "private_degree_obstruction_stderr.log",
           "result_file": out.name, "lean_execution": False, "official_checker_execution": False,
           "root_theorem_complete": False}
(root / "private_degree_obstruction_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
sys.stdout.buffer.write(run.stdout)
sys.stderr.buffer.write(run.stderr)
print(json.dumps({"receipt_status": receipt["status"], "exit_status": run.returncode,
                  "source_unchanged": before == after}, sort_keys=True))
sys.exit(run.returncode if before == after else 1)
