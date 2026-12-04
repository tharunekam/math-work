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
    try:
        run = subprocess.run(command, cwd=root / 'formal', capture_output=True, text=True, timeout=120)
        stdout, stderr, exit_code = run.stdout, run.stderr, run.returncode
    except subprocess.TimeoutExpired as error:
        stdout = error.stdout or b''
        stderr = error.stderr or b''
        stdout = stdout.decode(errors='replace') if isinstance(stdout, bytes) else stdout
        stderr = stderr.decode(errors='replace') if isinstance(stderr, bytes) else stderr
        stderr += '\nDiagnostic computation exceeded the 120-second probe budget; no successful proof claim.\n'
        exit_code = 124
    (results / (path.stem + '.stdout')).write_text(stdout)
    (results / (path.stem + '.stderr')).write_text(stderr)
    record = {'file': path.name, 'command': command, 'cwd': str(root / 'formal'),
              'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
              'exit_code': exit_code, 'seconds': time.monotonic() - start,
              'commit': os.environ['GITHUB_SHA'], 'official_checked': False}
    records.append(record)
    print(json.dumps(record), flush=True)
    print(stdout, end='', flush=True)
    print(stderr, end='', file=sys.stderr, flush=True)
    (results / 'diagnostics.json').write_text(json.dumps(records, indent=2) + '\n')
(results / 'diagnostics.json').write_text(json.dumps(records, indent=2) + '\n')
sys.exit(0 if records and all(r['exit_code'] == 0 for r in records) else 1)
