"""Exact diagnostics for the active-scaling and deletion identities."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import prod
from random import Random
import json

rng = Random(71258)
digest = sha256()
scaling_cases = 0
deletion_cases = 0
for coefficient in [6, 8]:
    for mask in range(512):
        n = 6
        rows = [[False] * n for _ in range(n)]
        for i in range(3):
            for j in range(3):
                rows[i][j+3] = bool(mask >> (3*i+j) & 1)
                rows[j+3][i] = not rows[i][j+3]
        p = [F(rng.randrange(1, 4), 4) for _ in range(n)]
        cover = set()
        for left in combinations(range(3), 2):
            for right in combinations(range(3, 6), 2):
                quad = (*left, *right)
                if all(sum(rows[i][j] for j in quad) == 1 for i in quad):
                    cover.add(rng.choice(list(combinations(quad, 3))))
        U = [sum(p[j] for j in range(n) if rows[i][j]) for i in range(n)]
        r = [max(1-u, 0) for u in U]
        active = {i for i in range(n) if U[i] < 1}
        US = [sum(p[j] for j in active if rows[i][j]) for i in range(n)]
        missing = [sum(prod(p[i] for i in face) for face in cover if len(set(face) & active) == j)
                   for j in range(4)]
        marginal = [sum(prod(p[j] for j in face if j != i) for face in cover if i in face)
                    for i in range(n)]
        gradient = [3*r[i]**2 - 6*sum(p[j]*r[j] for j in range(n) if rows[j][i])
                    + coefficient*marginal[i] for i in range(n)]
        D2 = sum(p[i]*r[i]**2 for i in active)
        ES = sum(p[i]*r[i]*US[i] for i in active)
        QS = sum(p[i]*US[i]**2 for i in active)
        first = sum(p[i]*gradient[i] for i in active)
        second = 6*QS - 12*ES + coefficient*(2*missing[2]+6*missing[3])
        assert first == 3*D2-6*ES+coefficient*(missing[1]+2*missing[2]+3*missing[3])
        assert second/6 == QS-D2-F(coefficient, 3)*(missing[1]+missing[2])+first/3
        scaling_cases += 1
        def objective(vertices):
            variance = sum(p[i]*max(1-sum(p[j] for j in vertices if rows[i][j]), 0)**2
                           for i in vertices)
            holes = sum(prod(p[i] for i in face) for face in cover if set(face) <= vertices)
            return 3*variance+coefficient*holes
        original = objective(set(range(n)))
        for v in range(n):
            difference = objective(set(range(n))-{v})-original+p[v]*gradient[v]
            remainder = sum(p[u]*(max(1-U[u]+p[v], 0)**2-r[u]**2-2*p[v]*r[u])
                            for u in range(n) if rows[u][v])
            assert difference == 3*remainder
            assert 0 <= difference <= 3*p[v]**2*sum(p[u] for u in range(n) if rows[u][v])
            deletion_cases += 1
        digest.update(json.dumps([coefficient, mask, list(map(str,p)), sorted(cover)], separators=(',', ':')).encode())

five_active_cases = 0
for values in product(range(1, 8), repeat=4):
    R, S, E, epsilon = [F(x, 8) for x in values]
    q = 1-R-E
    if q <= 0:
        continue
    for w_integer in range(9):
        w = F(w_integer, 8)
        if w > 1-epsilon:
            continue
        lower = 1-(1-S+w)*q
        upper = R+S-R*S+E*(epsilon-S)
        assert lower-upper == E*(1-epsilon)-w*q
        if 2*E+R > 1:
            assert lower > upper
        five_active_cases += 1
print(json.dumps(dict(active_scaling_identity_cases=scaling_cases,
                      single_vertex_remainder_cases=deletion_cases,
                      five_active_scalar_cases=five_active_cases,
                      instances_sha256=digest.hexdigest()), sort_keys=True))
