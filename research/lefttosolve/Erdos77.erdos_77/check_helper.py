#!/usr/bin/env python3
"""Capture a development Lean check; this does not replace the official checker."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('source', type=Path)
parser.add_argument('--timeout', type=int, default=1200)
parser.add_argument('--search-path', type=Path, action='append', default=[],
                    help='Private directory of previously checked dependency oleans (repeatable)')
parser.add_argument('--output', type=Path,
                    help='Optional private .olean output for later module imports')
args = parser.parse_args()
source = args.source.resolve()
source_bytes = source.read_bytes()
log = source.with_suffix('.log')
config = json.loads(Path('toolchain/environment.json').read_text())
lean = str(Path(config['lean_bin']) / 'lean')
env = os.environ.copy()
env['LEAN_PATH'] = os.pathsep.join(
    [str(path.resolve()) for path in args.search_path] + [config['direct_lean_path']])
env.pop('LEAN_SRC_PATH', None)
command = [lean, '-j1', '-DwarningAsError=true', '--json']
olean_output = args.output.resolve() if args.output else None
if olean_output is not None:
    olean_output.parent.mkdir(parents=True, exist_ok=True)
    command.extend(['-o', str(olean_output)])
command.append(source.name)
lean_version = subprocess.check_output([lean, '--version'], text=True).strip()
roots = {
    'upstream_commit': Path(config['upstream_root']),
    'fc_commit': Path(config['fc_root']),
    'mathlib_commit': Path(config['fc_root']) / '.lake/packages/mathlib',
}
commits = {
    key: subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'],
                                 text=True).strip()
    for key, root in roots.items()
}
for key, actual in commits.items():
    if actual != config[key]:
        raise SystemExit(f'Pinned repository mismatch for {key}: {actual} != {config[key]}')
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
begin = time.monotonic()
timed_out = False
with log.open('w') as output:
    process = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT,
                               env=env, cwd=source.parent, start_new_session=True)
    try:
        code = process.wait(timeout=args.timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        # Terminate this check's whole process group, never another lane's processes.
        try:
            os.killpg(process.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
        code = 124
    except BaseException:
        try:
            os.killpg(process.pid, signal.SIGTERM)
            process.wait(timeout=5)
        except ProcessLookupError:
            pass
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
        raise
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
        axioms[match.group(1)] = [name.strip() for name in match.group(2).split(',')
                                if name.strip()]
warnings = [m.get('data') for m in messages if m.get('severity') == 'warning']
errors = [m.get('data') for m in messages if m.get('severity') == 'error']
source_unchanged = source_bytes == source.read_bytes()
standard_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
accepted = (code == 0 and not timed_out and source_unchanged and not warnings
            and not errors and bool(axioms)
            and all(set(names) <= standard_axioms for names in axioms.values()))
receipt = {
    'scope': 'Development helper check only; not a solution of Erdos77.erdos_77.',
    'command': command,
    'cwd': str(source.parent),
    'LEAN_PATH': env['LEAN_PATH'],
    'started_utc': started,
    'elapsed_seconds': time.monotonic() - begin,
    'exit_code': code,
    'timed_out': timed_out,
    'source': source.name,
    'source_sha256': hashlib.sha256(source_bytes).hexdigest(),
    'source_unchanged_during_check': source_unchanged,
    'stdout_log': log.name,
    'stdout_sha256': hashlib.sha256(log.read_bytes()).hexdigest(),
    'lean_version': lean_version,
    'upstream_commit': commits['upstream_commit'],
    'formal_conjectures_commit': commits['fc_commit'],
    'mathlib_commit': commits['mathlib_commit'],
    'axioms': axioms,
    'warnings': warnings,
    'errors': errors,
    'accepted_helpers': accepted,
    'olean_sha256': (hashlib.sha256(olean_output.read_bytes()).hexdigest()
                     if accepted and olean_output is not None else None),
}
source.with_suffix('.receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2), flush=True)
print(log.read_text(), flush=True)
raise SystemExit(0 if accepted else (code or 1))
