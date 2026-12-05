"""Evaluate all grouped R5 comparisons covered by the exact diagonal counts."""
import csv
import json
import sys
from math import isqrt, prod
from pathlib import Path

here = Path(__file__).resolve().parent
rows = {int(k): v for k, v in json.loads((here / 'distribution.json').read_text()).items()}
for p, table in json.loads((here / 'through59' / 'periods.json').read_text()).items():
    rows.setdefault(int(p), table)

# Each occupancy row records a positive bin. A missing zero bin means no empty starts.
empty = {}
periods = {}
sources = [('diagonal-occupancy.csv', range(5, 67)),
           ('through101/diagonal-occupancy.csv', range(67, 102))]
for name, expected_cutoffs in sources:
    present = set()
    with (here / 'occupancy' / name).open(newline='') as stream:
        for row in csv.DictReader(stream):
            x, units, starts = map(int, (row['cutoff'], row['units'], row['starts']))
            present.add(x)
            empty.setdefault(x, 0)
            periods[x] = periods.get(x, 0) + starts
            if units == 0:
                empty[x] = starts
    assert present == set(expected_cutoffs)
primes = [n for n in range(2, max(empty) + 1)
          if all(n % d for d in range(2, isqrt(n) + 1))]
for x in range(1, 61):
    table = rows[max(cutoff for cutoff in rows if cutoff <= x)]
    count = sum(max(int(g) - x, 0) * int(n) for g, n in table['gaps'].items())
    if 'empty' in table:
        recorded = table['empty']
        assert count == (recorded[x] if x < len(recorded) else 0)
    if x in empty:
        assert empty[x] == count and periods[x] == int(table['period'])
    else:
        empty[x] = count
        periods[x] = int(table['period'])

writer = csv.writer(sys.stdout, lineterminator='\n')
writer.writerow(['x', 'k_min', 'k_max', 'X', 'P_x', 'P_X', 'E_X', 'P_x_times_E_X', 'strict'])
for x in range(1, max(empty) + 1):
    logx = x.bit_length() - 1
    first_constant_k = max(2, logx + 1)
    groups = {}
    for k in range(2, first_constant_k + 1):
        X = x * 2 ** (logx // k)
        groups.setdefault(X, []).append(k)
    for X, ks in groups.items():
        if X not in empty:
            continue
        small = prod(p for p in primes if p <= x)
        large = prod(p for p in primes if p <= X)
        assert large == periods[X]
        last_k = 'unbounded' if ks[-1] == first_constant_k else ks[-1]
        left = small * empty[X]
        writer.writerow([x, ks[0], last_k, X, small, large, empty[X], left, int(left < large)])
