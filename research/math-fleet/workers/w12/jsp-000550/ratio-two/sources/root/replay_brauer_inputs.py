#!/usr/bin/env python3
"""Bind exact regulator inputs to actual small-field PARI certificates."""
import datetime
import json
from pathlib import Path
import subprocess
import time
from replay_ratio2 import LANE, OUT, GP, ENV, sha, manifest

base = LANE / 'c/ratio2-brauer'
before = manifest(base, 'MANIFEST.sha256', LANE)
OUT.mkdir(parents=True, exist_ok=True)
start = datetime.datetime.now(datetime.timezone.utc).isoformat()
tick = time.monotonic()
cmd = [str(GP), '-fq', '-s', '512M', str(base/'export.gp'), str(base/'small.gp')]
run = subprocess.run(cmd, cwd=LANE, env=ENV, capture_output=True, timeout=300)
out = OUT / 'brauer-inputs.stdout'
err = OUT / 'brauer-inputs.stderr'
out.write_bytes(run.stdout)
err.write_bytes(run.stderr)
assert run.returncode == 0 and not run.stderr, (run.returncode, run.stderr.decode())
prep = subprocess.run(['python3', str(base/'prepare.py'), str(out)], capture_output=True, timeout=30)
assert prep.returncode == 0 and not prep.stderr, (prep.returncode, prep.stderr.decode())
assert prep.stdout == (base/'fields.json').read_bytes()
cert = ''.join(line+'\n' for line in run.stdout.decode().splitlines() if line.startswith('CERT '))
assert cert == (base/'small_cert.txt').read_text()
assert manifest(base, 'MANIFEST.sha256', LANE) == before
receipt = dict(started_at=start, finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    seconds=time.monotonic()-tick, command=cmd, returncode=run.returncode, stderr_empty=True,
    exact_unit_and_root_arrays_byte_identical=True, small_certificates_byte_identical=True,
    source_sha256=before, gp_sha256=sha(GP), stdout_sha256=sha(out), stderr_sha256=sha(err),
    scope='Natural sextic full certification and outer sextic class-only certification, bound to exact unit arrays; degree10 full certificate is separately replayed')
path = OUT / 'brauer-inputs.receipt.json'
path.write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(dict(verified=True, seconds=receipt['seconds'], receipt=str(path))))
