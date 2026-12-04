#!/usr/bin/env python3
"""Run an isolated Lean file against the existing cache under the shared lock.

This performs no Lake build, update, cache download, or checkout mutation.
Exit 75 means the shared runtime was busy; it is not a Lean proof failure.
"""
from __future__ import annotations

import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

RUNTIME = Path('/workspace/scratch/993f2fea07fd/lean-env')
FC = RUNTIME / 'formal-conjectures'
COMPILER = RUNTIME / 'lean-4.33.1-linux/bin/lean'

def main() -> int:
    if len(sys.argv) < 2:
        print('Usage: run_lean.py /absolute/Proof.lean [additional lean options]', file=sys.stderr)
        return 2
    source = Path(sys.argv[1]).resolve(strict=True)
    search_paths = [str(source.parent)] + [
        str(package / '.lake/build/lib/lean')
        for package in sorted((FC / '.lake/packages').iterdir())
        if (package / '.lake/build/lib/lean').is_dir()
    ] + [str(FC / '.lake/build/lib/lean')]
    environment = os.environ.copy()
    environment['LEAN_PATH'] = ':'.join(search_paths)
    command = ['flock', '--shared', '--timeout', '30', '--conflict-exit-code', '75',
               str(RUNTIME / 'runtime.lock'), str(COMPILER), str(source), *sys.argv[2:]]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    result = subprocess.run(command, cwd=source.parent, env=environment,
                            capture_output=True, text=True)
    finished = datetime.datetime.now(datetime.timezone.utc).isoformat()
    log = source.with_suffix('.lean.log')
    log.write_text(result.stdout + result.stderr)
    receipt = {
        'source': str(source), 'source_sha256_before': digest,
        'source_sha256_after': hashlib.sha256(source.read_bytes()).hexdigest(),
        'command': command, 'cwd': str(source.parent), 'LEAN_PATH': environment['LEAN_PATH'],
        'exit_code': result.returncode,
        'started_at': started, 'finished_at': finished, 'log': str(log),
        'runtime_lock_busy': result.returncode == 75,
        'formal_conjectures_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
        'mathlib_commit': '0df444a360eaa60ab8c11dca51a86af692955474',
        'lean_version': '4.33.1',
        'scope': 'Local kernel execution only; not organizer acceptance or statement-fidelity review.'
    }
    source.with_suffix('.lean.receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(result.stdout, end='')
    print(result.stderr, end='', file=sys.stderr)
    print(json.dumps({'exit_code': result.returncode, 'receipt': str(source.with_suffix('.lean.receipt.json'))}))
    return result.returncode

if __name__ == '__main__':
    raise SystemExit(main())
