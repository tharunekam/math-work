"""Evaluate every diagonal frequency comparison available in the full-period tables."""
import csv
import json
import sys
from math import prod
from pathlib import Path

rows = {int(k): v for k, v in json.loads(
    Path(__file__).with_name('distribution.json').read_text()).items()}
larger = json.loads((Path(__file__).parent / 'through59' / 'periods.json').read_text())
for cutoff, table in larger.items():
    rows.setdefault(int(cutoff), table)
primes = sorted(set(rows) - {1})
assert primes[-1] == 59  # The next prime is 61.
writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow(['x', 'k_min', 'k_max', 'X', 'P_x', 'P_X', 'E_X', 'P_x_times_E_X', 'strict'])
for x in range(1, 61):
    logx = x.bit_length() - 1
    first_constant_k = max(2, logx + 1)
    groups = {}
    for k in range(2, first_constant_k + 1):
        X = x * 2 ** (logx // k)
        groups.setdefault(X, []).append(k)
    for X, ks in groups.items():
        if X >= 61:
            continue
        table = rows[max(cutoff for cutoff in rows if cutoff <= X)]
        small = prod(p for p in primes if p <= x)
        large = prod(p for p in primes if p <= X)
        assert large == int(table['period'])
        empty = sum(max(int(g) - X, 0) * int(count) for g, count in table['gaps'].items())
        if 'empty' in table:
            tabulated = table['empty']
            assert empty == (tabulated[X] if X < len(tabulated) else 0)
        last_k = 'unbounded' if ks[-1] == first_constant_k else ks[-1]
        writer.writerow([x, ks[0], last_k, X, small, large, empty,
                         small * empty, int(small * empty < large)])
