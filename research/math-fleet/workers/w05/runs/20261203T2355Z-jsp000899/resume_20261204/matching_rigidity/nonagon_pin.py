"""Finite-field certificate for eight nonagon sites and five nondiameter pins."""
from collections import Counter
from itertools import combinations, product

P = 1009
assert all(P % k for k in range(2, 32))
W = 337
assert pow(W, 9, P) == 1 and pow(W, 3, P) != 1
TRACE = [(pow(W, j, P) + pow(W, -j, P)) % P for j in range(9)]
assert len(set(TRACE[:5])) == 5
OLD = {(2 - t) % P for t in TRACE[1:5]}
SQUARE_ROOTS = {a*a % P: a for a in range(P)}
DELTA = 11
assert DELTA not in SQUARE_ROOTS

# Encode a+b*sqrt(DELTA) by a+P*b for 0 <= a,b < P.
def add(a, b):
    return (a % P + b % P) % P + P * ((a // P + b // P) % P)

def scale(a, t):
    return (a % P * t) % P + P * ((a // P * t) % P)

def multiply(a, b):
    x, y = a % P, a // P
    z, t = b % P, b // P
    return (x*z + DELTA*y*t) % P + P * ((x*t+y*z) % P)

def square_root(d):
    if d in SQUARE_ROOTS:
        return SQUARE_ROOTS[d]
    return P * SQUARE_ROOTS[d * pow(DELTA, -1, P) % P]

def spoke(r, t):
    return add(add(1, multiply(r, r)), scale(r, -t))

def between(axis_difference, r, s):
    return add(add(multiply(r, r), multiply(s, s)),
               scale(multiply(r, s), -TRACE[axis_difference % 9]))

def nonspecial_radii():
    candidates = {}
    for j, t in enumerate(TRACE[:5]):
        for index in range(1, 4):
            c = (2 - TRACE[index]) % P
            assert c != 1 and ((2-t) % P == c) == (j == index)
            if j == index:
                assert t != 2
            disc = (t*t - 4*(1-c)) % P
            root = square_root(disc)
            assert multiply(root, root) == disc
            for sign in (-1, 1):
                r = scale(add(t, scale(root, sign)), pow(2, -1, P))
                assert spoke(r, t) == c
                if r in (0, 1):
                    continue
                fresh = frozenset(spoke(r, x) for x in TRACE[:5]) - OLD
                if len(fresh) <= 4:
                    candidates[r] = fresh
    return candidates

def special_candidates(triple, palette):
    candidates = set()
    inverse = pow(TRACE[1] - TRACE[2], -1, P)
    for a, b in product(palette, repeat=2):
        r = scale(add(b, scale(a, -1)), inverse)
        if all(spoke(r, t) in palette for t in TRACE[1:5]) and all(
            between(q, r, s) in palette for q, s in triple
        ):
            candidates.add(r)
    return candidates

def run():
    fresh = nonspecial_radii()
    sites = sorted((q, r) for q in range(1, 9) for r in fresh)
    edges = {}
    for i, j in combinations(range(len(sites)), 2):
        q, r = sites[i]
        k, s = sites[j]
        if q == k:
            continue  # Each nonspecial axis already contains an anchor.
        value = between(q-k, r, s)
        needed = (fresh[r] | fresh[s] | {value}) - OLD
        if len(needed) <= 4:
            edges[i, j] = needed

    counts = Counter()
    def extend(row, rest, values):
        counts[len(row)] += 1
        if len(row) == 3:
            assert len(values) == 4
            triple = [sites[i] for i in row]
            assert special_candidates(triple, values | OLD) == {1}
        for offset, j in enumerate(rest):
            needed = values | fresh[sites[j][1]]
            for i in row:
                needed |= edges[i, j]
            if len(needed) <= 4:
                extend(row + (j,), [t for t in rest[offset+1:] if (j,t) in edges], needed)
    extend((), list(range(len(sites))), frozenset())
    print('prime', P, 'order-nine root', W, 'quadratic nonresidue', DELTA)
    print('candidate radii', len(fresh), 'sites', len(sites), 'pairs', len(edges))
    print('joint cliques by size', dict(sorted(counts.items())))
    print('every triple uses four fresh residues and permits only special radius one')
    assert counts == {0:1, 1:208, 2:112, 3:54}

if __name__ == '__main__':
    run()
