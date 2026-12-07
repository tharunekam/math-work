"""Exact finite diagnostics for SECOND_ORDER.md."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import prod
from random import Random
import json

rng = Random(7123404)
digest = sha256()
identity_cases = 0
pair_cases = 0
cover_cases = 0
wall_cases = 0

def adjacency(na, nb, mask):
    n = na + nb
    rows = [[False] * n for _ in range(n)]
    for i in range(na):
        for j in range(nb):
            a, b = i, na + j
            rows[a][b] = bool(mask >> (i * nb + j) & 1)
            rows[b][a] = not rows[a][b]
    return rows

def squares(na, nb, rows):
    result = []
    for aa in combinations(range(na), 2):
        for bb in combinations(range(na, na + nb), 2):
            quad = (*aa, *bb)
            if all(sum(rows[u][v] for v in quad) == 1 for u in quad):
                result.append(quad)
    return result

def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))

for case in range(1024):
    coefficient = 6 if case < 512 else 8
    mask = case % 512
    na = nb = 3
    n = 6
    rows = adjacency(na, nb, mask)
    p = [F(1 + rng.randrange(3), 4) for _ in range(n)]
    cover = {rng.choice(list(combinations(quad, 3))) for quad in squares(na, nb, rows)}
    U = [sum(p[j] for j in range(n) if rows[i][j]) for i in range(n)]
    r = [max(1 - u, 0) for u in U]
    marginal = [sum(prod(p[j] for j in face if j != i) for face in cover if i in face)
                for i in range(n)]
    grad = [3 * r[i]**2 - 6 * sum(p[j] * r[j] for j in range(n) if rows[j][i])
            + coefficient * marginal[i] for i in range(n)]
    pair_mass = [[sum(p[next(k for k in face if k != i and k != j)]
                       for face in cover if i in face and j in face) if i != j else F(0)
                  for j in range(n)] for i in range(n)]
    matrices = []
    for include_wall in [False, True]:
        active = [u <= 1 if include_wall else u < 1 for u in U]
        matrix = [[sum(p[k] for k in range(n) if active[k] and rows[k][i] and rows[k][j])
                   - r[i] * rows[i][j] - r[j] * rows[j][i] + F(coefficient, 6) * pair_mass[i][j]
                   for j in range(n)] for i in range(n)]
        matrices.append(matrix)
        for i in range(n):
            incoming = sum(p[j] for j in range(n) if active[j] and rows[j][i])
            assert dot(matrix[i], p) == incoming - r[i] + grad[i] / 3
        for part in [range(na), range(na, n)]:
            for i, j in combinations(part, 2):
                distinguishing = sum(p[u] for u in range(n)
                                     if active[u] and rows[u][i] != rows[u][j])
                assert matrix[i][i] + matrix[j][j] - 2 * matrix[i][j] == distinguishing - F(coefficient, 3) * pair_mass[i][j]
                pair_cases += 1
    strict = matrices[0]
    hA = sum(p[i] for i in range(na) if U[i] < 1)
    hB = sum(p[i] for i in range(na, n) if U[i] < 1)
    Z = dot(p, r)
    gA = sum(p[i] * grad[i] for i in range(na))
    gB = sum(p[i] * grad[i] for i in range(na, n))
    HAA = 6 * sum(p[i] * p[j] * strict[i][j] for i in range(na) for j in range(na))
    HBB = 6 * sum(p[i] * p[j] * strict[i][j] for i in range(na, n) for j in range(na, n))
    HAB = 6 * sum(p[i] * p[j] * strict[i][j] for i in range(na) for j in range(na, n))
    assert HAA == 6 * hB - 4 * Z + F(2, 3) * (2 * gA - gB)
    assert HBB == 6 * hA - 4 * Z + F(2, 3) * (2 * gB - gA)
    assert HAB == -2 * Z + F(2, 3) * (gA + gB)
    wall_cases += any(u == 1 for u in U)
    for part, opposite in [(range(na), range(na, n)), (range(na, n), range(na))]:
        for i, j in combinations(part, 2):
            X = [u for u in opposite if rows[i][u] and rows[u][j]]
            Y = [u for u in opposite if rows[j][u] and rows[u][i]]
            T = {u for u in opposite if tuple(sorted((i, j, u))) in cover}
            assert T <= set(X + Y)
            X0, Y0 = [u for u in X if u not in T], [u for u in Y if u not in T]
            total = F(0)
            for x in X0:
                for y in Y0:
                    fi, fj = tuple(sorted((i, x, y))), tuple(sorted((j, x, y)))
                    assert fi in cover or fj in cover
                    total += p[x] * p[y] * (p[i] * (fi in cover) + p[j] * (fj in cover))
            assert total >= min(p[i], p[j]) * sum(p[x] for x in X0) * sum(p[y] for y in Y0)
            cover_cases += 1
    identity_cases += 1
    digest.update(json.dumps([coefficient, mask, list(map(str, p)), sorted(cover)], separators=(',', ':')).encode())

deletion_cases = 0
while deletion_cases < 512:
    coefficient = 6 if deletion_cases % 2 == 0 else 8
    na, nb = rng.randrange(3, 6), rng.randrange(3, 6)
    n = na + nb
    rows = adjacency(na, nb, rng.randrange(1 << (na * nb)))
    p = [F(1 + rng.randrange(3), 4) for _ in range(n)]
    U = [sum(p[j] for j in range(n) if rows[i][j]) for i in range(n)]
    incoming = [i for i in range(n) if rows[i][0]]
    outgoing = [i for i in range(n) if rows[0][i]]
    if U[0] < 1 or any(U[i] < 1 for i in incoming):
        continue
    cover = set()
    for quad in squares(na, nb, rows):
        face = tuple(i for i in quad if i != 0) if 0 in quad else rng.choice(list(combinations(quad, 3)))
        cover.add(tuple(sorted(face)))
    assert all(0 not in face for face in cover)
    retained = set(range(1, na)) | set(outgoing)
    def objective(vertices):
        variance = sum(p[i] * max(1 - sum(p[j] for j in vertices if rows[i][j]), 0)**2
                       for i in vertices)
        missing = sum(prod(p[i] for i in face) for face in cover if set(face) <= vertices)
        return 3 * variance + coefficient * missing
    assert objective(retained) <= objective(set(range(n)))
    assert sum(p[i] for i in retained) >= 1
    assert 0 < p[0] < 1
    deletion_cases += 1
    digest.update(json.dumps([coefficient, rows, list(map(str, p)), sorted(cover)], separators=(',', ':')).encode())

print(json.dumps(dict(hessian_identity_cases=identity_cases,
                      endpoint_pair_identity_cases=pair_cases,
                      pair_cover_charge_cases=cover_cases,
                      instances_on_residual_walls=wall_cases,
                      generalized_boundary_deletions=deletion_cases,
                      instances_sha256=digest.hexdigest()), sort_keys=True))
