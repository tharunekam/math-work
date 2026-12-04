#!/usr/bin/env python3
"""Preserve the exact process receipt for expansion_exchanges_check.py."""

import datetime as dt
import hashlib
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
sources = [root / name for name in ("expansion_exchanges_run.py", "expansion_exchanges_check.py",
                                   "lex_private_check.py", "skeptic_exhaustive.py")]
before = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
command = [sys.executable, str(root / "expansion_exchanges_check.py"), "--max-n", "6",
           "--out", str(root / "expansion_exchanges_results.json")]
started = dt.datetime.now(dt.timezone.utc).isoformat()
run = subprocess.run(command, cwd=root, capture_output=True)
finished = dt.datetime.now(dt.timezone.utc).isoformat()
(root / "expansion_exchanges_stdout.log").write_bytes(run.stdout)
(root / "expansion_exchanges_stderr.log").write_bytes(run.stderr)
after = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
receipt = {"command_argv": command, "cwd": str(root), "python_version": sys.version,
           "started_at_utc": started, "finished_at_utc": finished, "exit_status": run.returncode,
           "source_sha256_before": before, "source_sha256_after": after,
           "source_unchanged": before == after,
           "stdout_sha256": hashlib.sha256(run.stdout).hexdigest(),
           "stderr_sha256": hashlib.sha256(run.stderr).hexdigest(),
           "stdout_file": "expansion_exchanges_stdout.log", "stderr_file": "expansion_exchanges_stderr.log",
           "result_file": "expansion_exchanges_results.json", "lean_execution": False,
           "official_checker_execution": False, "root_theorem_complete": False}
out = root / receipt["result_file"]
if out.exists():
    receipt["result_sha256"] = hashlib.sha256(out.read_bytes()).hexdigest()
receipt["status"] = "PASS" if run.returncode == 0 and before == after else "FAIL"
(root / "expansion_exchanges_receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status": receipt["status"], "exit_status": run.returncode,
                  "source_unchanged": before == after, "receipt": str(root / "expansion_exchanges_receipt.json")}, sort_keys=True))
if run.returncode:
    sys.stderr.buffer.write(run.stderr)
sys.exit(run.returncode if before == after else 1)
