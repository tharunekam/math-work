#!/usr/bin/env python3
"""Capture a development Lean check; this does not replace the official checker."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path)
parser.add_argument('--timeout', type=int, default=1200)
args = parser.parse_args()
source = args.source
source_bytes = source.read_bytes()
log = source.with_suffix('.log')
command = ['python3', 'toolchain/run_lean.py', '-DwarningAsError=true', '--json', str(source)]
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
begin = time.monotonic()
timed_out = False
with log.open('w') as output:
    try:
        result = subprocess.run(command, stdout=output, stderr=subprocess.STDOUT,
                                timeout=args.timeout)
        code = result.returncode
    except subprocess.TimeoutExpired:
        timed_out = True
        code = 124
messages = []
for line in log.read_text().splitlines():
    try:
        messages.append(json.loads(line))
    except ValueError:
        pass
axioms = {}
for message in messages:
    match = re.search(r"'([^']+)' depends on axioms: \[([^]]*)\]", message.get('data', ''))
    if match:
        axioms[match.group(1)] = match.group(2).split(', ') if match.group(2) else []
receipt = {
    'scope': 'Development helper check only; not a solution of Erdos77.erdos_77.',
    'command': command,
    'started_utc': started,
    'elapsed_seconds': time.monotonic() - begin,
    'exit_code': code,
    'timed_out': timed_out,
    'source': source.name,
    'source_sha256': hashlib.sha256(source_bytes).hexdigest(),
    'source_unchanged_during_check': source_bytes == source.read_bytes(),
    'stdout_log': log.name,
    'stdout_sha256': hashlib.sha256(log.read_bytes()).hexdigest(),
    'lean_version': '4.33.1',
    'formal_conjectures_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_commit': '0df444a360eaa60ab8c11dca51a86af692955474',
    'axioms': axioms,
    'warnings': [m.get('data') for m in messages if m.get('severity') == 'warning'],
    'errors': [m.get('data') for m in messages if m.get('severity') == 'error'],
}
source.with_suffix('.receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2), flush=True)
print(log.read_text(), flush=True)
raise SystemExit(code)
