#!/usr/bin/env python3
"""Exact integer verification of all coefficients in the ordinary square certificate."""
from itertools import combinations
import json
import numpy as np

out = []
for n in range(2, 18, 2):
    es = list(combinations(range(n), 2))
    size = len(es)
    F = np.zeros((n*n, size), dtype=np.int64)
    D = np.zeros((n-1, size), dtype=np.int64)
    S = np.zeros((2*n-3, size), dtype=np.int64)
    signs = np.zeros(size, dtype=np.int64)
    distance = np.zeros(size, dtype=np.int64)
    for j, (a, b) in enumerate(es):
        F[a*n+b, j] = F[b*n+a, j] = 1
        D[b-a-1, j] = 1
        S[a+b-1, j] = 1
        signs[j] = (-1)**(a+b)
        distance[j] = b-a
    R = np.zeros((n, n*n), dtype=np.int64)
    J = np.zeros_like(R)
    A = np.zeros_like(R)
    K = np.zeros_like(R)
    for a in range(n):
        for b in range(n):
            pos = a*n+b
            d = (b-a) % n
            s = (a+b) % n
            R[d, pos] = J[s, pos] = 1
            A[d, pos] = 1 if b-a == d else -1
            K[s, pos] = 1 if a+b == s else -1
    for family in (R, J, A, K):
        assert np.array_equal(family @ family.T, n*np.eye(n, dtype=np.int64))
    expected_cross = np.array([[2 if (d-s) % 2 == 0 else 0
                                for s in range(n)] for d in range(n)], dtype=np.int64)
    assert np.array_equal(R @ J.T, expected_cross)
    assert np.array_equal(A @ K.T, np.zeros((n, n), dtype=np.int64))
    RF, JF, AF, KF = R@F, J@F, A@F, K@F
    for d in range(1, n):
        assert np.array_equal(RF[d], D[d-1]+D[n-d-1])
        assert np.array_equal(AF[d], D[d-1]-D[n-d-1])
    for s in range(n):
        lo = S[s-1] if 1 <= s <= 2*n-3 else np.zeros(size, dtype=np.int64)
        hi = S[s+n-1] if 1 <= s+n <= 2*n-3 else np.zeros(size, dtype=np.int64)
        assert np.array_equal(JF[s], 2*(lo+hi))
        assert np.array_equal(KF[s], 2*(lo-hi))
    residual_plus = n*F - R.T@RF - J.T@JF
    residual_minus = n*F - A.T@AF - K.T@KF
    ones = np.ones(size, dtype=np.int64)
    claimed = (4*n*n*np.eye(size, dtype=np.int64)
               - 4*n*(D.T@D + 2*S.T@S)
               + 8*(np.outer(ones, ones)+np.outer(signs, signs)))
    observed = residual_plus.T@residual_plus + residual_minus.T@residual_minus
    assert np.array_equal(claimed, observed)
    within = np.zeros((size, size), dtype=np.int64)
    for d in range(1, n):
        inds = [j for j, e in enumerate(es) if e[1]-e[0] == d]
        for j, k in combinations(inds, 2):
            within[j, j] += 1
            within[k, k] += 1
            within[j, k] -= 1
            within[k, j] -= 1
    assert np.array_equal(within, np.diag(n-distance)-D.T@D)
    out.append({"n": n, "pair_dimension": size,
                "integer_quadratic_coefficients_checked": size*size,
                "all_identities_exact": True})
print(json.dumps({"status": "PASS", "arithmetic": "integer int64; maximum n16",
                  "scope": "finite exact identity reproduction; general proof in companion note",
                  "checks": out}, indent=2))
