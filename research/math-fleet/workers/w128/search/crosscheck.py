"""Brute force small optima and challenge the induction search with deliberately false upper bounds."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('executable', type=Path)
parser.add_argument('--anchors', type=int, default=8)
args = parser.parse_args()
base = Path(__file__).resolve().parent
target = dict(tuple(map(int, row.split())) for row in (base/'targets.tsv').read_text().splitlines())
opts = {}
for n in range(1, 19):
    lines = [sum(1 << (a+j*d) for j in range(4)) for d in range(1,(n-1)//3+1) for a in range(n-3*d)]
    best = max(mask.bit_count() for mask in range(1 << n) if all(mask & line != line for line in lines))
    assert best == target[n], (n, best, target[n])
    opts[n] = best
tested = []
with tempfile.TemporaryDirectory() as temp:
    filename = Path(temp)/'targets.tsv'
    for n in range(2, 45):
        if target[n] != target[n-1]+1:
            continue
        filename.write_text(''.join(f'{j} {target[j] - (j==n)}\n' for j in range(1, n+1)))
        r = subprocess.run([str(args.executable.resolve()), str(filename), str(n), str(args.anchors)],
            capture_output=True, text=True, env={**os.environ,'OMP_NUM_THREADS':'1'})
        assert r.returncode == 1, (n, r.stdout, r.stderr)
        points = list(map(int, r.stderr.strip().split('counterexample:')[1].split()))
        assert points == sorted(set(points)) and len(points) == target[n]
        assert points[0] == 1 and points[-1] == n
        assert all(not all(a+i*d in points for i in range(4)) for a in points for d in range(1, (n-a)//3+1))
        tested.append(n)
print(json.dumps({'bruteforce_optima':opts, 'deliberately_false_upper_bounds_rejected_with_checked_witness': tested, 'anchor_count': args.anchors}, indent=2))
