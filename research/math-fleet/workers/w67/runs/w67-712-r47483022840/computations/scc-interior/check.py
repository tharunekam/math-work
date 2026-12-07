"""Exact rational diagnostics for the generic argument in REDUCTION.md."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import Random
import hashlib
import json

scalar_cases = 0
for a in range(9):
    for d in range(9):
        for x in range(-8, a + 1):
            A, D, X = Q(a, 4), Q(d, 4), Q(x, 4)
            assert max(X, 0)**2 - max(X-D, 0)**2 <= 2*A*D
            scalar_cases += 1

rng = Random(7121207)
digest = hashlib.sha256()
boundary_cases = 0
gradient_cases = 0
while boundary_cases < 512:
    na, nb = rng.randrange(2, 6), rng.randrange(2, 6)
    n = na + nb
    rows = [0] * n
    for a in range(na):
        for b in range(na, n):
            if rng.randrange(2):
                rows[a] |= 1 << b
            else:
                rows[b] |= 1 << a
    weights = [Q(1)] + [Q(rng.randrange(1, 9), 8) for _ in range(n-1)]
    outgoing = [v for v in range(na, n) if rows[0] >> v & 1]
    incoming = [v for v in range(na, n) if rows[v] & 1]
    if sum(weights[v] for v in outgoing) < 1:
        continue
    squares = []
    for left in combinations(range(na), 2):
        for right in combinations(range(na, n), 2):
            quad = (*left, *right)
            if all(sum(rows[v] >> w & 1 for w in quad) == 1 for v in quad):
                squares.append(quad)
    cover = set()
    for quad in squares:
        if 0 in quad:
            face = tuple(v for v in quad if v != 0)
        else:
            face = rng.choice(list(combinations(quad, 3)))
        cover.add(tuple(sorted(face)))
    assert all(any(tuple(face) in cover for face in combinations(q, 3))
               for q in squares)
    assert not any(0 in face for face in cover)
    retained = set(range(1, na)) | set(outgoing)

    def quantities(vertices):
        U = {v: sum(weights[w] for w in vertices if rows[v] >> w & 1)
             for v in vertices}
        r = {v: max(1-U[v], 0) for v in vertices}
        M = sum(prod(weights[v] for v in face)
                for face in cover if set(face) <= vertices)
        variance = sum(weights[v]*r[v]**2 for v in vertices)
        return U, r, M, 3*variance + 6*M

    all_vertices = set(range(n))
    U, residual, M, before = quantities(all_vertices)
    new_U, new_residual, new_M, after = quantities(retained)
    assert residual[0] == 0
    assert all(residual[v] == 0 for v in incoming)
    forced_cost = Q(0)
    for w in range(1, na):
        A = sum(weights[u] for u in outgoing if rows[u] >> w & 1)
        D = sum(weights[z] for z in incoming if rows[w] >> z & 1)
        C = sum(weights[u] for u in outgoing if rows[w] >> u & 1)
        assert U[w] == C+D and new_U[w] == C
        assert 1-C <= A
        assert new_residual[w]**2 - residual[w]**2 <= 2*A*D
        for u in outgoing:
            for z in incoming:
                if rows[u] >> w & 1 and rows[w] >> z & 1:
                    assert tuple(sorted([u, w, z])) in cover
        forced_cost += weights[w]*A*D
    assert M-new_M >= forced_cost
    assert before >= after
    assert sum(weights[v] for v in retained) >= 1
    assert all(new_U[v] == U[v] for v in outgoing)

    marginal = {v: sum(prod(weights[w] for w in face if w != v)
                       for face in cover if v in face)
                for v in all_vertices}
    derivative = {
        v: 3*residual[v]**2
           - 6*sum(weights[u]*residual[u] for u in all_vertices
                   if rows[u] >> v & 1)
           + 6*marginal[v]
        for v in all_vertices}
    D1 = sum(weights[v]*residual[v] for v in all_vertices)
    D2 = sum(weights[v]*residual[v]**2 for v in all_vertices)
    euler = sum(weights[v]*derivative[v] for v in all_vertices)
    assert euler == 9*D2 - 6*D1 + 18*M
    assert before == 2*D1 + euler/3
    a = sum(weights[:na])
    b = sum(weights[na:])
    assert D1 >= a+b-a*b
    assert sum(weights[v]*marginal[v] for v in all_vertices) == 3*M
    digest.update(json.dumps([rows, list(map(str, weights)), sorted(cover)],
                             separators=(',', ':')).encode())
    boundary_cases += 1
    gradient_cases += 1

print(json.dumps(dict(
    scalar_loss_cases=scalar_cases,
    exact_boundary_deletions=boundary_cases,
    exact_gradient_identities=gradient_cases,
    generated_instances_sha256=digest.hexdigest()), sort_keys=True))
