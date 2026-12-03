#!/usr/bin/env python3
"""Materialize official lint prerequisites from the private checker's current HEAD."""
from pathlib import Path
import subprocess
import sys

checker = Path(__file__).resolve().parent.parent / 'upstream'
if len(sys.argv) != 2:
    raise SystemExit('Usage: runtime/prepare-target.py proofs/<exact-target>.lean')
paths = subprocess.check_output(
    [sys.executable, '-I', 'tools/proof_checkout.py', '--prerequisites', sys.argv[1]],
    cwd=checker, text=True,
).splitlines()
for directory in ('proofs', 'statements', 'reductions'):
    (checker / directory).mkdir(exist_ok=True)
if paths:
    present = subprocess.check_output(
        ['git', '--literal-pathspecs', 'ls-tree', '-z', '--name-only', 'HEAD', '--', *paths],
        cwd=checker,
    ).decode().split('\0')
    present = [path for path in present if path]
    for path in present:
        expected = subprocess.check_output(
            ['git', 'rev-parse', 'HEAD:' + path], cwd=checker, text=True,
        ).strip()
        existing = checker / path
        if existing.exists():
            actual = subprocess.check_output(
                ['git', 'hash-object', path], cwd=checker, text=True,
            ).strip()
            if actual != expected:
                raise SystemExit('Local prerequisite differs from HEAD; refusing overwrite: ' + path)
        else:
            subprocess.run(
                ['git', '--literal-pathspecs', 'restore', '--ignore-skip-worktree-bits',
                 '--source=HEAD', '--worktree', '--', path], cwd=checker, check=True,
            )
        print(expected, path)
else:
    print('No merged statement/reduction prerequisites required.')
