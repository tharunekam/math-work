from collections import Counter
from pathlib import Path
import json
import re
import sys

parent = Path(sys.argv[1]).read_text()
expected = json.loads(Path(sys.argv[2]).read_text())
table = re.search(r'y % 3125 ∈ \(\[([^\]]+)\]', parent)
assert table is not None
residues = [int(word) for word in table[1].split(',')]
assert len(set(residues)) == len(residues) == len(expected) == 143
assert residues == [row['r'] for row in expected]

def step(x):
    return x // 5 if x % 5 == 0 else 5 * (x // 5 + x + 1)

stops = Counter()
tested = 0
for row in expected:
    a, b, n = 3125, row['r'], 0
    trace = [[a, b, n]]
    while a > 3125 or b >= row['r']:
        assert a % 5 == 0 and a >= 3125 and b >= row['r']
        if b % 5 == 0:
            a, b, n = a // 5, b // 5, n + 1
        else:
            # This omitted uncompressed iterate is larger than aq+b for all q.
            a, b, n = a // 5 + a, b // 5 + b + 1, n + 2
        trace.append([a, b, n])
        assert len(trace) <= 6
    assert (a,b,n,trace) == (row['a'],row['b'],row['steps'],row['hist'])
    stops[(n,a)] += 1
    for q in range(4097):
        y = x = 3125 * q + row['r']
        for i in range(1,n+1):
            x = step(x)
            assert i == n or x >= y
        assert x == a * q + b < y
        tested += 1
assert stops == {(7,1080):80,(9,1296):63}
assert tested == 585871
print('143 affine traces matched; 585871 direct first-descent replays matched')
