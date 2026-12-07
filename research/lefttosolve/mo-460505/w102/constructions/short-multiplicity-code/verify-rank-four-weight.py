"""Exhaustive secant matching in the ternary projective three-space."""
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json


def axis(v):
    first = next(x for x in v if x % 3)
    return tuple(x * first % 3 for x in v)


points = sorted({axis(v) for v in product(range(3), repeat=4) if any(v)})
index = {v: i for i, v in enumerate(points)}
basis = tuple(index[tuple(int(i == j) for j in range(4))] for i in range(4))
other = sorted(set(range(40)) - set(basis))
lines = {}
for x, y in combinations(range(40), 2):
    new = [index[axis(tuple(a + t*b for a, b in zip(points[x], points[y])))] for t in (1, 2)]
    line = frozenset((x, y, *new))
    lines[x, y] = lines[y, x] = line
assert len(points) == 40 and len(set(lines.values())) == 130


def matching_size(edges):
    neighbors = [0] * 40
    mask = 0
    for u, v in edges:
        neighbors[u] |= 1 << v
        neighbors[v] |= 1 << u
        mask |= (1 << u) | (1 << v)

    @lru_cache(maxsize=None)
    def visit(m):
        if not m:
            return 0
        active = (i for i in range(40) if m & (1 << i))
        u = min(active, key=lambda j: (neighbors[j] & m).bit_count())
        rest = m ^ (1 << u)
        best = visit(rest)
        available = neighbors[u] & rest
        while available:
            bit = available & -available
            best = max(best, 1 + visit(rest ^ bit))
            available ^= bit
        return best

    return visit(mask)


def sections():
    found = []
    for n in range(4, 41):
        for a in range(2):
            for b in range(110 - a):
                c = 40 + 3*39 - 13*a - 4*b
                d = 109 - a - b - c
                if not (0 <= c and 0 <= d and n + 3*39 <= 4*a + 2*b + c):
                    continue
                secants = max(0, n + 3*39 - 4*a - b - c)
                if secants <= min(b, comb(n, 2) - 6*a):
                    found.append((n, a, b, c, d, secants))
    return found


counts = {n: 0 for n in range(4, 9)}
largest = {n: 0 for n in counts}


def extend(cap, start):
    n = len(cap)
    counts[n] += 1
    edges = [tuple(lines[x, y] - cap) for x, y in combinations(cap, 2)]
    assert all(len(edge) == 2 for edge in edges)
    largest[n] = max(largest[n], matching_size(edges))
    if n == 8:
        return
    forbidden = set().union(*(lines[x, y] for x, y in combinations(cap, 2)))
    for j in range(start, len(other)):
        if other[j] not in forbidden:
            extend(cap | {other[j]}, j + 1)


extend(set(basis), 0)
rows = sections()
assert counts == {4: 1, 5: 24, 6: 204, 7: 712, 8: 890}
assert largest == {4: 6, 5: 10, 6: 10, 7: 10, 8: 12}
assert rows == [(6, 0, 16, 93, 0, 14), (7, 0, 16, 93, 0, 15),
                (7, 1, 12, 96, 0, 12), (8, 0, 16, 93, 0, 16)]
print(json.dumps({"normalized_caps": counts, "maximum_disjoint_noncap_secants": largest,
                  "incidence_cases": rows}, sort_keys=True))
