#!/usr/bin/env python3
"""Capture the finite residual checker's exact process result."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
sources = [Path(__file__).resolve(), root / 'residual_private_check.py',
           root / 'lex_private_check.py', root / 'skeptic_exhaustive.py']
before = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
argv = [sys.executable,str(root/'residual_private_check.py')]
start = dt.datetime.now(dt.timezone.utc).isoformat()
run = subprocess.run(argv,cwd=root,capture_output=True,timeout=90)
end = dt.datetime.now(dt.timezone.utc).isoformat()
stdout,stderr = root/'residual_private_stdout.log',root/'residual_private_stderr.log'
stdout.write_bytes(run.stdout)
stderr.write_bytes(run.stderr)
after = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
outputs = [stdout,stderr,root/'residual_private_results.json']
status = 'PASS' if run.returncode == 0 and before == after else 'FAIL'
receipt = {'status':status,'exit_status':run.returncode,'command_argv':argv,
           'cwd':str(root),'started_at_utc':start,'finished_at_utc':end,'python_version':sys.version,
           'source_sha256_before':before,'source_sha256_after':after,'source_unchanged':before==after,
           'output_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in outputs if p.exists()},
           'root_theorem_complete':False,'official_checker_run':False,'lean_execution':False}
(root/'residual_private_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
sys.stdout.buffer.write(run.stdout)
sys.stderr.buffer.write(run.stderr)
sys.exit(run.returncode if before==after else 1)
