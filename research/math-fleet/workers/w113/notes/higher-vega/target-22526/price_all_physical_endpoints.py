"""Discover and exactly replay a lottery of physical half selectors on given integral rays.

Use solve(label, rays). Rays follow the twelve original mask-22526 sites in s.
Candidate discovery uses SciPy. A returned proof passes the integer mixed-energy test.
"""
import json, sys, itertools
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
sites = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14]

def adj(a, b):
    if a > b:
        return adj(b, a)
    if a == b:
        return 0
    if b < 8:
        return int(3 <= b - a <= 5)
    if a < 8:
        return int(b < 14 and (b - 8) % 3 == a // 3)
    if b < 14:
        return int(b - a in (1, 5))
    if a < 14:
        return int((a - 8) % 2 == b - 14)
    return 1
adjacency = np.array([[adj(i, j) for i in sites] for j in sites])
bits = np.arange(4096)[:, None] >> np.arange(12) & 1

def pool(v):
    """List all half-box endpoints, retaining only minimizers at sharp capacities."""
    masses = sum(v)
    base = 2 * bits * v
    r = masses - base.sum(axis=1)
    opts = []
    labels = []
    for j in range(12):
        good = np.flatnonzero((bits[:, j] == 0) & (r >= 0) & (r <= 2 * v[j]))
        Q = base[good].copy()
        Q[:, j] = r[good]
        opts.append(Q)
        labels.extend(13 * good + j)
    allq = np.concatenate(opts)
    Y, ids = np.unique(allq, axis=0, return_index=True)
    codes = np.array(labels)[ids]
    D = Y @ adjacency
    L = np.sum(Y * D, axis=1)
    sharp = 25 * min(L) == 4 * masses * masses
    if sharp:
        keep = 25 * L == 4 * masses * masses
        Y, D, L, codes = (Y[keep], D[keep], L[keep], codes[keep])
    return (Y.astype(np.float32) / masses, D.astype(np.float32) / masses, L.astype(np.float32) / (masses * masses), codes.astype(np.uint16), Y.astype(np.int16))

def solve(path, rays, cap=90, *, sparse=True):
    """Try to certify every normalized convex combination of the supplied rays.

    The label seeds the deterministic discovery search. A pending record describes
    one unsuccessful search. Every returned proof passed exact integer checks.
    """
    if not rays or any(len(row) != len(sites) for row in rays):
        raise ValueError("Expected a nonempty family of twelve-coordinate rays.")
    for row in rays:
        if any(type(x) is not int or x < 0 or x > 16383 for x in row) or sum(row) == 0:
            raise ValueError("Expected nonnegative integral capacities with a nonzero total; the compact endpoint store supports coordinates through 16383.")
    capacity = np.array(rays, np.int64)
    n = len(capacity)
    masses = capacity.sum(axis=1)
    endpoint_pools = [pool(v) for v in capacity]
    rng = np.random.default_rng(635112 + sum((ord(c) for c in path)))
    all_pairs = [(i, j) for i in range(n) for j in range(i + 1)]
    L = np.array([i for i, j in all_pairs])
    R = np.array([j for i, j in all_pairs])
    sharp = [i for i, p in enumerate(endpoint_pools) if p[2].min() >= 4 / 25 - 1e-07]
    assignments = []
    columns = []
    key = set()
    constraints = set(((int(i), int(i)) for i in range(n)))
    constraints.update((tuple(sorted(map(int, row), reverse=True)) for row in rng.integers(n, size=(min(400, n * n // 12), 2))))
    constraints.update(((i, j) for i in sharp for j in sharp if i >= j))
    if not sparse:
        constraints = set(all_pairs)
    rows = sorted(constraints)
    left_constraints = np.array([i for i, j in rows])
    right_constraints = np.array([j for i, j in rows])
    ys = []
    ds = []

    def column(y, dy):
        return 6.25 * np.einsum('rp,rp->r', y[left_constraints], dy[right_constraints])

    def separate(x):
        active = np.flatnonzero(x > 1e-09)
        worst = 0.0
        records = []
        for l in range(0, n, 128):
            B = sum((x[k] * (ys[k][l:l + 128] @ ds[k].T) for k in active)) * 6.25
            worst = max(worst, float(B.max()))
            nn = min(32, B.size)
            top = np.argpartition(B.ravel(), -nn)[-nn:]
            records.extend(((float(B.flat[t]), max(l + int(t) // n, int(t) % n), min(l + int(t) // n, int(t) % n)) for t in top if B.flat[t] > 1 + 2e-08))
        return (worst, sorted(set(records), reverse=True))

    def add(c):
        c = tuple(map(int, c))
        if c in key:
            return False
        y = np.array([h[4][k] for h, k in zip(endpoint_pools, c)]) / masses[:, None]
        dy = y @ adjacency
        assignments.append(c)
        ys.append(y)
        ds.append(dy)
        columns.append(column(y, dy))
        key.add(c)
        return True

    def direction(field, pen):
        return tuple((int(np.argmin(h[0] @ field.astype(np.float32) + pen * h[2])) for h in endpoint_pools))
    for j in range(12):
        for sign in [1, -1]:
            add(direction(np.eye(12)[j] * sign, 0.15))
    for k in range(95):
        h = endpoint_pools[rng.integers(n)]
        cand = np.flatnonzero(h[2] <= h[2].min() + 0.008)
        v = int(rng.choice(cand))
        field = h[1][v] + rng.uniform(-0.08, 0.08, 12)
        add(direction(field, rng.choice([0, 0.25, 1.0, 2.0])))
    add(tuple((int(np.argmin(h[2])) for h in endpoint_pools)))

    def optcol(c, dual_matrix, early=False):
        c = np.array(c).copy()
        Y = np.array([endpoint_pools[i][0][c[i]] for i in range(n)])
        D = Y @ adjacency
        for step in range(15):
            changed = False
            for i in rng.permutation(n):
                w = dual_matrix[i].copy()
                w[i] = 0
                hold = w @ D
                scores = endpoint_pools[i][0] @ hold.astype(np.float32) + dual_matrix[i, i] * endpoint_pools[i][2]
                j = int(np.argmin(scores))
                if scores[c[i]] > scores[j] + 1e-08:
                    c[i] = j
                    Y[i] = endpoint_pools[i][0][j]
                    D[i] = endpoint_pools[i][1][j]
                    changed = True
            if not changed:
                break
        score = np.sum((dual_matrix + np.diag(dual_matrix.diagonal())) * (Y @ D.T)) * 0.5 * 6.25
        return (float(score), tuple(c))

    def integerize(x):
        """Recover a positive integral lottery satisfying every original ray pair."""
        act = np.flatnonzero(x > 1e-09)
        support_assignments = [assignments[k] for k in act]
        approximate = x[act]
        special = []
        for i, j in all_pairs:
            g = [4 * int(masses[i]) * int(masses[j]) - 25 * int(endpoint_pools[i][4][c[i]] @ adjacency @ endpoint_pools[j][4][c[j]]) for c in support_assignments]
            norm = max(map(abs, g))
            if norm:
                rr = abs(np.dot(np.array(g, dtype=float) / norm, approximate))
                if rr < 5e-07:
                    special.append((rr, g))
        echelon = []
        from math import gcd
        for r, row in sorted(special, key=lambda v: v[0]):
            row = list(row)
            for k, base in echelon:
                if row[k]:
                    a, b = (base[k], row[k])
                    row = [a * x - b * y for x, y in zip(row, base)]
                    gg = gcd(*row)
                    if gg > 1:
                        row = [x // gg for x in row]
            pivot = next((k for k, v in enumerate(row) if v), None)
            if pivot is not None:
                echelon.append((pivot, row))
            if len(echelon) == len(support_assignments) - 1:
                break
        for sc in [10000, 1000000, 1000000000]:
            rr = [Fraction(round(z * sc)) for z in approximate]
            for k, v in echelon:
                rr[k] = Fraction()
            for k, v in echelon[::-1]:
                rr[k] = -sum((a * b for a, b in zip(rr, v))) / v[k]
            if min(rr) < 0 or max(rr) == 0:
                continue
            import math
            den = math.lcm(*(t.denominator for t in rr))
            ws = [int(t * den) for t in rr]
            gg = gcd(*ws)
            ws = [v // gg for v in ws]
            if any((sum((w * (4 * int(masses[i]) * int(masses[j]) - 25 * int(endpoint_pools[i][4][c[i]] @ adjacency @ endpoint_pools[j][4][c[j]])) for c, w in zip(support_assignments, ws))) < 0 for i, j in all_pairs)):
                continue
            return {'n': n, 'terms': [{'kind': 'physical', 'weight': str(w), 'endpoint': [int(h[3][c[i]]) for i, h in enumerate(endpoint_pools)]} for w, c in zip(ws, support_assignments) if w]}
        return None
    for it in range(cap):
        M = np.asarray(columns).T
        skip = (M.min(axis=1) > 1 - 2e-10) & (M.max(axis=1) < 1 + 2e-10)
        lp = linprog(-np.ones(len(assignments)), A_ub=M[~skip], b_ub=np.ones(sum(~skip)), bounds=(0, None), method='highs')
        assert lp.success
        x = lp.x / lp.x.sum()
        val = 1 / lp.x.sum()
        active = np.flatnonzero(x > 1e-09)
        if val < 1 + 1e-07:
            worst, violations = separate(x)
            ext = [(i, j) for vv, i, j in violations if (i, j) not in constraints]
            if ext:
                for pair in ext[:60]:
                    constraints.add(pair)
                    rows.append(pair)
                left_constraints = np.array([i for i, j in rows])
                right_constraints = np.array([j for i, j in rows])
                columns = [column(y, dy) for y, dy in zip(ys, ds)]
                continue
            if worst > 1 + 1e-07:
                raise ArithmeticError('separation missed existing inequality')
            proof = integerize(x)
            if proof:
                return {'path': path, 'W': rays, 'proof': proof, 'it': it, 'columns': len(assignments), 'val': val, 'pool_sizes': [len(h[0]) for h in endpoint_pools]}
        d = np.zeros(len(rows))
        d[~skip] = lp.ineqlin.marginals
        d /= d.sum()
        dual_matrix = np.zeros((n, n))
        dual_matrix[left_constraints, right_constraints] = d
        dual_matrix[right_constraints, left_constraints] = d
        starts = [assignments[k] for k in active[np.argsort(-x[active])[:8]]]
        starts.extend((assignments[k] for k in rng.choice(len(assignments), min(8, len(assignments)), False)))
        candidates = {}
        for c in starts:
            if rng.random() < 0.4:
                c = tuple((k if rng.random() < 0.8 else int(rng.integers(len(endpoint_pools[i][0]))) for i, k in enumerate(c)))
            score, c = optcol(c, dual_matrix)
            if c not in key and score < val - 1e-07:
                candidates[c] = score
        if not candidates:
            return {'path': path, 'pending': True, 'it': it, 'val': val, 'columns': len(assignments)}
        for c, z in sorted(candidates.items(), key=lambda v: v[1])[:10]:
            add(c)
    return {'path': path, 'pending': True, 'it': it, 'val': val, 'columns': len(assignments)}
