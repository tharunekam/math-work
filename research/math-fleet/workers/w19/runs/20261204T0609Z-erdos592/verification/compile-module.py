"""Compile an owned module against read-only pinned caches under the caller's lock."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

base = Path(__file__).resolve().parent
runtime = Path('/workspace/scratch/993f2fea07fd/lean-env')
fc = runtime / 'formal-conjectures'
lean = runtime / 'lean-4.33.1-linux/bin/lean'
module = sys.argv[1]
if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', module):
    raise SystemExit('Expected an owned scratch module name')
source_dir = base / 'scratch-modules'
source = source_dir / (module + '.lean')
source_bytes = source.read_bytes()
out = source_dir / 'out'
out.mkdir(exist_ok=True)
paths = [out, base / 'fc/.lake/build/lib/lean', fc / '.lake/build/lib/lean']
paths.extend(sorted((fc / '.lake/packages').glob('*/.lake/build/lib/lean')))
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(str(p) for p in paths if p.exists())
env['PATH'] = str(lean.parent) + ':' + env.get('PATH', '')
command = [str(lean), '-j1', '-R', '.', '-o', 'out/' + module + '.olean', module + '.lean']
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
log_dir = base / 'results' / module
log_dir.mkdir(parents=True, exist_ok=True)
print(json.dumps({'module': module, 'started_at_utc': started,
                  'command': ['lean'] + command[1:]}), flush=True)
with (log_dir / 'compile.log').open('w') as logfile:
    process = subprocess.Popen(command, cwd=source_dir, env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, bufsize=1)
    chunks = []
    for line in process.stdout:
        chunks.append(line)
        logfile.write(line)
        logfile.flush()
        print(line, end='', flush=True)
    status = process.wait()
log = ''.join(chunks)
receipt = {
    'module': module,
    'started_at_utc': started,
    'finished_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'command': ['lean'] + command[1:],
    'cwd_relative_to_verifier': 'scratch-modules',
    'compiler': subprocess.check_output([str(lean), '--version'], text=True).strip(),
    'formal_conjectures_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_commit': '0df444a360eaa60ab8c11dca51a86af692955474',
    'source_sha256': hashlib.sha256(source_bytes).hexdigest(),
    'source_unchanged': source_bytes == source.read_bytes(),
    'exit_status': status,
    'stdout': log,
    'stderr': '',
    'output_capture': 'stderr merged into stdout in original arrival order',
    'cache_access': 'read-only; shared runtime lock held by caller',
    'official_root_check': False,
}
(log_dir / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
raise SystemExit(status)
