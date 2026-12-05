#!/usr/bin/env python3
"""All maximal minors of the two signed sheets, by exact fraction-free elimination."""
from collections import Counter
from itertools import combinations
from math import gcd, comb
import json

PATHS = [[[3,0],[3,2],[3,4],[1,4],[-1,4],[-3,4],[-3,2],[-3,0]],[[6,9],[6,7],[6,5],[6,3],[6,1],[6,-1],[6,-3],[6,-5],[6,-7],[6,-9],[6,-11],[4,-11],[2,-11],[0,-11],[-2,-11],[-4,-11],[-4,-9],[-6,-9]]]

def matrix(paths):
    size = sum(len(path) - 1 for path in paths)
    rows = [[0] * size for _ in range(size + 2)]
    offset = 0
    for path in paths:
        count = len(path) - 1
        assert all(a == -b for a, b in zip(path[0], path[-1]))
        for i in range(count):
            col = offset + i
            rows[col][col] = 1
            rows[col][offset + (i + 1) % count] = -1 if i + 1 < count else 1
            step = tuple(a - b for a, b in zip(path[i], path[i + 1]))
            assert sorted(map(abs, step)) == [0, 2]
            for j in range(2):
                rows[size+j][col] = step[j] // 2
        offset += count
    return rows

def determinant(rows):
    a = [row[:] for row in rows]
    previous = sign = 1
    for j in range(len(a) - 1):
        k = next((i for i in range(j, len(a)) if a[i][j]), None)
        if k is None:
            return 0
        if j != k:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for k in range(j + 1, len(a)):
                numerator = a[i][k] * pivot - a[i][j] * a[j][k]
                assert numerator % previous == 0
                a[i][k] = numerator // previous
        previous = pivot
    return sign * a[-1][-1]

def audit():
    a = matrix(PATHS)
    m = len(a[0])
    hist = Counter()
    for p,q in combinations(range(m+2),2):
        hist[abs(determinant([row for i,row in enumerate(a) if i not in (p,q)]))] += 1
    odd = Counter(abs(x*v-y*u) for x,y in PATHS[0][:-1] for u,v in PATHS[1][:-1])
    assert sum(hist.values()) == comb(m+2,2)
    assert {k:n for k,n in hist.items() if k%2} == odd
    assert min(odd) == 3 and hist[1] == 0 and gcd(*hist) == 1
    assert abs(determinant(a[:m])) == 4
    assert all(sum(row[i] != 0 for row in a) == 3 for i in range(m))
    return dict(shape=[m+2,m], maximal_minors=sum(hist.values()), gcd=gcd(*hist),
                absolute_determinants=dict(sorted(hist.items())), tree_choices=sum(odd.values()))

if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
