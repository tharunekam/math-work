#!/usr/bin/env python3
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def inspect(n):
    lo = [8**i for i in range(n)]
    row = []
    for k, (i, j) in enumerate(combinations(range(n), 2), n):
        row.extend((lo[i] + 8**k, lo[j] + 8**k))
    sites = set(row)
    pairs = [x+y for x, y in combinations_with_replacement(row, 2)]
    assert len(pairs) == len(set(pairs))
    sums = Counter(x+y+z for x, y, z in combinations_with_replacement(row, 3))
    signed = Counter(a+b-c for a in row for b in row for c in row if c not in (a, b))
    assert not (sites & signed.keys())
    assert max(sums.values()) == 2
    assert sum(a == 2 for a in sums.values()) == n*(n-1)*(n-2)//6
    assert max(signed.values()) == 4
    maximum = n*(n-1)//2 + (n*n)//4
    # Choose both incidences of each edge crossing the bipartition; otherwise one.
    chosen = []
    for k, (i, j) in enumerate(combinations(range(n), 2), n):
        chosen.append(lo[i] + 8**k)
        if i < n//2 <= j:
            chosen.append(lo[j] + 8**k)
    triple = [x+y+z for x,y,z in combinations_with_replacement(chosen,3)]
    assert len(chosen) == maximum and len(set(triple)) == len(triple)
    return dict(n=n, sites=len(row), colliding_sums=sum(v==2 for v in sums.values()),
                signed_peak=max(signed.values()), exact_B3_maximum=maximum)


if __name__ == "__main__":
    print(json.dumps([inspect(n) for n in range(3, 11)], separators=(",",":")))
