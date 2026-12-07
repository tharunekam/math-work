"""Regenerate the original region rays, find rational halves, and verify every pair."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parent
expected = json.loads((source / 'replay-counts.json').read_text())

def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

with TemporaryDirectory() as folder:
    work = Path(folder)
    run('node', source / 'emit-original-rays.mjs', work)
    for name in ('check-segments', 'verify-witnesses'):
        run(os.environ.get('CXX', 'c++'), '-std=c++20', '-O3', source / (name + '.cpp'), '-o', work / name)
    for root, row in expected.items():
        capacities = work / ('rays-' + root + '.txt')
        witnesses = work / (root + '.bin')
        open_pairs = work / (root + '.open')
        assert digest(capacities) == row['rays_sha256']
        n = row['rays']
        search = json.loads(run(work / 'check-segments', capacities, open_pairs, '0', str(n), witnesses,
                                stdout=subprocess.PIPE).stdout)
        assert search['pairs'] == n * (n + 1) // 2
        assert search['weak_only'] == search['unpriced'] == 0
        assert open_pairs.stat().st_size == 0
        assert digest(witnesses) == row['witnesses_sha256']
        checked = json.loads(run(work / 'verify-witnesses', capacities, witnesses, stdout=subprocess.PIPE).stdout)
        assert checked == {key: row[key] for key in ('pairs', 'strict_interiors', 'balanced_hull', 'rays')}
        print(root, checked, flush=True)
