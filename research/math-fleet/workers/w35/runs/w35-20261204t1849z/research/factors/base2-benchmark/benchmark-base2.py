#!/usr/bin/env python3
"""Bounded comparison of documented arithmetic representations, not a theorem."""
import hashlib, json, subprocess, time
from datetime import datetime, timezone
from pathlib import Path

root = Path(__file__).resolve().parent
out = root / 'base2-benchmark'
out.mkdir(exist_ok=True)
source = root / 'search-a/aur-q7321-L.txt'
data = source.read_bytes()
n = int(data)
assert pow(2, 14642, n) == n - 1
ecm = root / 'tools/bin/ecm'
results = []
for name, extra in [('automatic', []), ('forced-base2', ['-base2', '14642'])]:
    command = [str(ecm), '-v', '-sigma', '3000000', '-maxmem', '128'] + extra + ['10000', '1000000']
    at = datetime.now(timezone.utc).isoformat()
    started = time.monotonic()
    try:
        r = subprocess.run(command, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
        code, stdout, stderr, timed_out = r.returncode, r.stdout, r.stderr, False
    except subprocess.TimeoutExpired as e:
        code, stdout, stderr, timed_out = None, e.stdout or b'', e.stderr or b'', True
    (out / (name + '.stdout')).write_bytes(stdout)
    (out / (name + '.stderr')).write_bytes(stderr)
    results.append(dict(name=name,command=command,started_utc=at,elapsed_seconds=time.monotonic()-started,exit_code=code,timed_out=timed_out))
    print(json.dumps(results[-1]), flush=True)
receipt = dict(purpose='Performance comparison only; repeated sigma intentional across representations.',q=7321,component='L',sigma=3000000,input_sha256=hashlib.sha256(data).hexdigest(),ecm_sha256=hashlib.sha256(ecm.read_bytes()).hexdigest(),input_divides_2_power_plus_1=True,documentation='GMP-ECM7.0.4 ecm.xml option-base2: input must divide 2^n+1 for n>0.',results=results,formal_theorem_verified=False)
(out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
