import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path(os.environ['GITHUB_WORKSPACE'])
source = root / 'evidence/research/math-fleet/workers/w40/runs/20261204T2003Z/kernel-smoke'
results = root / 'results'
results.mkdir(exist_ok=True)
records = []
for path in sorted(source.glob('*.lean')):
    output = results / path.name
    output.write_bytes(path.read_bytes())
    start = time.monotonic()
    command = ['lake', 'env', 'lean', str(path)]
    run = subprocess.run(command, cwd=root / 'formal', capture_output=True, text=True, timeout=1800)
    (results / (path.stem + '.stdout')).write_text(run.stdout)
    (results / (path.stem + '.stderr')).write_text(run.stderr)
    record = {'file': path.name, 'command': command, 'cwd': str(root / 'formal'),
              'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
              'exit_code': run.returncode, 'seconds': time.monotonic() - start,
              'commit': os.environ['GITHUB_SHA'], 'official_checked': False}
    records.append(record)
    print(json.dumps(record), flush=True)
    print(run.stdout, end='', flush=True)
    print(run.stderr, end='', file=sys.stderr, flush=True)
(results / 'diagnostics.json').write_text(json.dumps(records, indent=2) + '\n')
sys.exit(0 if records and all(r['exit_code'] == 0 for r in records) else 1)
