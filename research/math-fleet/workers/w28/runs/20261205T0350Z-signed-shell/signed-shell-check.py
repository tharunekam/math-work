#!/usr/bin/env python3
"""Finite sanity checks only; no analytic conclusion."""
from itertools import product
from fractions import Fraction
from math import prod
cases = 0
for d in range(2, 7):
    for C in product([1, 2, 4, 8], repeat=d-2):
        B = prod(C)
        for K in [1, 2, 4, 8, 16, 32]:
            Q = prod(min(c, K) for c in C)
            assert Q * prod(max(Fraction(1), Fraction(c, K)) for c in C) == B
            assert Q * prod(1 + Fraction(c, K) for c in C) <= 2**(d-2) * B
            cases += 1
assert cases == 2046
print("shell identities verified:", cases)
N = 500000
phi = list(range(N+1))
for p in range(2, N+1):
    if phi[p] == p:
        for i in range(p, N+1, p):
            phi[i] -= phi[i] // p
sol = {k: [] for k in [-1, 1]}
zero, poles = [], []
for m in range(1, N+1):
    k = 4*phi[m] - 3*m
    if k in sol:
        sol[k].append(m)
    if k == 0:
        zero.append(m)
    if k < 0 and 8*phi[m] == -k:
        poles.append(m)
print("signed defect 1:", sol, "zero defects", zero, "negative weight poles", poles)
