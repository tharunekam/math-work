"""Check short edge exchanges and the Q4 construction without optimization."""
from contextlib import redirect_stdout
from itertools import combinations
from os import devnull
from pathlib import Path
import runpy

with open(devnull, 'w') as sink, redirect_stdout(sink):
    data = runpy.run_path(str(Path(__file__).with_name('verify.py')))
base = {(i, v) for i, vs in enumerate(data['selected']) for v in vs}


def defect(edges, n):
    counts = [0, 0]
    for i, j in combinations(range(n), 2):
        for v in range(1 << n):
            if v & (1 << i | 1 << j):
                continue
            a = sum(edge in edges for edge in [(i, v), (i, v ^ (1 << j))])
            b = sum(edge in edges for edge in [(j, v), (j, v ^ (1 << i))])
            assert a+b < 4
            counts[0] += (a == b == 0)
            counts[1] += (a+b == 2 and a != b)
    return counts[0]-counts[1]


assert len(base) == 126 and defect(base, 6) == 1
for rem, add in [({(0,12), (1,5), (1,45)}, {(0,4), (0,44), (1,13)}),
                 ({(2,1), (2,41), (4,13)}, {(2,9), (4,5), (4,45)})]:
    changed = (base - rem) | add
    assert len(changed) == 126 and defect(changed, 6) == 0
cube4 = {(i, v) for i in range(4) for v in range(16) if not v & (1 << i)}
removed = {(0,0), (0,14), (1,5), (1,8), (2,2), (2,9), (3,3), (3,4)}
assert len(cube4-removed) == 24 and defect(cube4-removed, 4) == 0
print('Checked two exact equal-cardinality defect reductions and the 24-edge Q4 witness.')
