"""Independent augmenting-path check of the sharp width on finite families."""
from itertools import combinations
from math import lcm
import json


def matching(rows, m, width):
    occupied = {}

    def insert(row, visited):
        for x in range((m // row + 1) * row, m + width + 1, row):
            if x in visited:
                continue
            visited.add(x)
            if x not in occupied or insert(occupied[x], visited):
                occupied[x] = row
                return True
        return False

    return all(insert(row, set()) for row in rows)


def dissociated(rows):
    sums = {0}
    for d in rows:
        shifted = {s + d for s in sums}
        if sums & shifted:
            return False
        sums |= shifted
    return True


def verify(rows):
    small, large = rows[-2:]
    width = max(large, 2 * small)
    period = lcm(*rows)
    assert all(matching(rows, m, width) for m in range(period)), rows
    m = 0 if large >= 2 * small else lcm(small, large) - small
    assert not matching(rows, m, width - 1), rows
    return period


cases = [ds for k in range(2, 6) for ds in combinations(range(1, 10), k) if dissociated(ds[:-1])]
cases.extend([(4, 7, 9, 11), (9, 10, 12), (17, 18, 20, 24)])
periods = [verify(ds) for ds in cases]
print(json.dumps({'families': len(cases), 'upper_bound_translates': sum(periods),
                  'explicit_lower_witnesses': len(cases), 'largest_period': max(periods),
                  'selected': {str(ds): max(ds[-1], 2 * ds[-2]) for ds in cases[-3:]}}, indent=2))
