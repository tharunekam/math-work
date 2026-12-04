#!/usr/bin/env python3
"""Exact arithmetic for the k=10 covariance splice example; not a Lean checker."""
from fractions import Fraction as F
from math import comb

k, m, t = 10, 5, 8
r = lambda i: comb(m, i) * t**i if 1 <= i <= m else 0
b = lambda i: m * comb(t, i) if 1 <= i <= t else 0
terms = [F(r(i)*b(k-i), 2**(i*(k-i))) for i in range(1, k)]
z = sum(terms)
load = sum(i*(k-i)*terms[i-1] for i in range(1, k)) / (m*t)**2
w = (m*t)**2 * load**2
margin = (1-z)**2 - w
assert z == F(605,1024)
assert 2*z == F(605,512) > 1
assert load == F(141,16384)
assert w == F(497025,4194304)
assert margin == F(205219,4194304) > 0
print(f"Z_R=Z_B={z}; Z={2*z}; per-edge load={load}; W={w}; strict margin={margin}")
