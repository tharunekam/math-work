#!/usr/bin/env python3
"""Run the unmodified pinned checker once and preserve its real outputs."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import subprocess
import time

root = Path(__file__).resolve().parent
repo = root / 'official-checker'
runtime = root.parents[1] / 'lean-env'
wrapper = root.parent / 'tools/runtime_lock.sh'
target = 'proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean'
verdict = root / 'official-verdict.json'
log = root / 'official-checker.log'
source = repo / target
pins_path = root / 'checker-source-pins.json'
before = hashlib.sha256(source.read_bytes()).hexdigest()
stamp = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
started = stamp()
begin = time.monotonic()
cmd = ['bash', str(wrapper), 'exclusive', str(runtime), '--', 'bash', '-c',
       'source "$1"; cd "$2"; bash tools/check.sh "$3" "$4"', 'w07-official-check',
       str(runtime / 'env.sh'), str(repo), target, str(verdict)]
with log.open('wb') as stream:
    result = subprocess.run(cmd, stdout=stream, stderr=subprocess.STDOUT, check=False)
receipt = {
    'target': 'Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1',
    'source_path': target,
    'source_sha256_before': before,
    'source_sha256_after': hashlib.sha256(source.read_bytes()).hexdigest(),
    'source_bytes': source.stat().st_size,
    'started_at': started,
    'completed_at': stamp(),
    'elapsed_seconds': time.monotonic() - begin,
    'command_argv': cmd,
    'exit_code': result.returncode,
    'stdout_stderr_log': log.name,
    'stdout_stderr_sha256': hashlib.sha256(log.read_bytes()).hexdigest(),
    'checker_source_pins': json.loads(pins_path.read_text()),
}
if verdict.exists():
    receipt['verdict_sha256'] = hashlib.sha256(verdict.read_bytes()).hexdigest()
    receipt['verdict'] = json.loads(verdict.read_text())
(root / 'official-checker-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'exit_code': result.returncode, 'source_sha256': before,
                  'elapsed_seconds': receipt['elapsed_seconds'],
                  'verdict': receipt.get('verdict')}))
raise SystemExit(result.returncode)
