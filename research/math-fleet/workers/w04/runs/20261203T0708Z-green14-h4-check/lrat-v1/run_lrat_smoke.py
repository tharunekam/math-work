#!/usr/bin/env python3
"""Check a small kernel-only LRAT interface example; this is not an H4 proof."""
import datetime
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time

root = Path('/workspace/scratch/3a0c62df6bd8')
source = root / 'fleet-w04/lrat-candidate/H4LratSmoke.lean'
dest = root / 'fleet-w04/green14-check/diagnostic-lrat-smoke-v1'
fc = root / 'lean-runtime/formal-conjectures'
dest.mkdir(exist_ok=False)
raw = source.read_bytes()
digest = lambda b: hashlib.sha256(b).hexdigest()
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
stage = fc / source.name
stage.write_bytes(raw)
cmd = ['timeout', '60', 'lake', 'env', 'lean', '--json', '--profile', stage.name]
receipt = {'kind': 'kernel_only_lrat_smoke_not_H4', 'started_at': now(),
           'source_sha256': digest(raw), 'source_bytes': len(raw),
           'script_sha256': digest(Path(__file__).read_bytes()),
           'command': cmd, 'working_directory': str(fc),
           'official_verdict': None, 'full_H4_proof_compiled': False}
(dest / 'run.json').write_text(json.dumps(receipt, indent=2) + '\n')
start = time.monotonic()
with (dest / 'stdout.jsonl').open('wb') as out, (dest / 'stderr.log').open('wb') as err:
    proc = subprocess.run(cmd, cwd=fc, stdout=out, stderr=err)
receipt.update(finished_at=now(), exit_code=proc.returncode,
               elapsed_seconds=round(time.monotonic()-start, 3),
               source_unchanged=source.read_bytes() == raw,
               stage_unchanged=stage.read_bytes() == raw,
               waited_children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
receipt['outputs'] = {name: {'bytes': (dest/name).stat().st_size,
                             'sha256': digest((dest/name).read_bytes())}
                      for name in ['stdout.jsonl', 'stderr.log']}
(dest / 'run.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
raise SystemExit(proc.returncode)
