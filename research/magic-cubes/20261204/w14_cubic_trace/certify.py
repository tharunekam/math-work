"""Collect a good residue disk for every trace left after the collinearity test."""
from collections import Counter, defaultdict
from pathlib import Path

here = Path(__file__).resolve().parent
table = here.parent / 'highrank_after8/cubic_survivors59.tsv'
rows = [tuple(map(int, row.split())) for row in table.read_text().splitlines()[1:]]
assert len(set(rows)) == len(rows) == 736
zero = lambda r: sum(r[i] == r[i+1] == 0 for i in (0, 2, 4))
assert Counter(map(zero, rows)) == {3: 1, 2: 692, 1: 6, 0: 37}
targets = [r for r in rows if zero(r) < 2]
good = defaultdict(list)
for p in (43, 67):
    seen = set()
    for row in (here / f'complete{p}.tsv').read_text().splitlines():
        prime, u, i, *counts = map(int, row.split())
        assert prime == p and 0 <= i < len(targets) and (u, i) not in seen
        seen.add((u, i))
        assert len(counts) == 8 and min(counts) >= 0
        if not any(counts[:5]):
            simple, double, triple = counts[5:]
            assert simple + double + triple > 0
            good[i].append((p, u, simple, double, triple))
print('i a12 b12 a13 b13 a23 b23 p u simple double triple')
for i, trace in enumerate(targets):
    print(i, *trace, *min(good[i]))
