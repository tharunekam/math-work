from itertools import combinations
import json


def closure(facets):
    return {s for f in facets for k in range(len(f) + 1) for s in combinations(sorted(f), k)}


def faces(V, k):
    return set(combinations(sorted(V), k))


def cone(v, C):
    assert all(v not in s for s in C)
    return C | {tuple(sorted((v,) + s)) for s in C}


def standard(V, d, v):
    assert v in V
    return cone(v, {s for k in range(d + 1) for s in faces(V - {v}, k)})


def boundary(rows, cols):
    idx = {r: i for i, r in enumerate(rows)}
    a = [[0] * len(cols) for _ in rows]
    for j, s in enumerate(cols):
        for k in range(len(s)):
            a[idx[s[:k] + s[k+1:]]][j] = (-1)**k
    return a


def unit_rank(a):
    a = [r[:] for r in a]
    if not a:
        return 0
    n, m = len(a), len(a[0])
    r = 0
    while r < min(n, m):
        hit = next(((i, j) for i in range(r, n) for j in range(r, m) if abs(a[i][j]) == 1), None)
        if hit is None:
            assert not any(a[i][j] for i in range(r, n) for j in range(r, m))
            break
        i, j = hit
        a[r], a[i] = a[i], a[r]
        for row in a:
            row[r], row[j] = row[j], row[r]
        for i in range(r + 1, n):
            c = a[i][r] * a[r][r]
            for j in range(r, m):
                a[i][j] -= c * a[r][j]
        r += 1
    return r


def audit(C):
    assert closure(C) == C
    layers = [sorted(s for s in C if len(s) == k) for k in range(max(map(len, C)) + 1)]
    maps = [boundary(layers[k-1], layers[k]) for k in range(1, len(layers))]
    for a, b in zip(maps, maps[1:]):
        assert all(sum(x*y for x, y in zip(row, col)) == 0 for row in a for col in zip(*b))
    ranks = [0] + [unit_rank(a) for a in maps] + [0]
    assert all(ranks[k] + ranks[k+1] == len(L) for k, L in enumerate(layers))
    return {'faces_by_cardinality': [len(L) for L in layers], 'boundary_unit_ranks': ranks[1:-1]}


V = set(range(1, 7))
D = closure([(1, 2, 3, 4), (1, 3, 4, 5), (1, 4, 5, 6)])
L = closure([(2, 3, 4), (3, 4, 5)])
assert L <= D
X = D | cone(0, L)
Lpad = L | closure([(1, 2), (2, 6)])
Dnew = standard(V, 3, 1)
Lnew = standard(V, 2, 3)
assert D <= Dnew and Lpad <= Lnew <= Dnew
Y = Dnew | cone(0, Lnew)
assert X <= Y and faces(V | {0}, 3) <= Y and max(map(len, Y)) == 4
assert {tuple(s[1:]) for s in X if 0 in s} == L
assert {tuple(s[1:]) for s in Y if 0 in s} == Lnew
print(json.dumps({k: audit(c) for k, c in [('old_deletion', D), ('old_link', L), ('old_complex', X), ('padded_link', Lpad), ('new_deletion', Dnew), ('new_link', Lnew), ('completed_complex', Y)]}, indent=2, sort_keys=True))
