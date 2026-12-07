#!/usr/bin/env python3
"""Check the scalar inequalities for unconditional-outer-placement.md exactly."""
from fractions import Fraction as F
from math import factorial, isqrt

n0 = 2**100
a, b = F(1, 16), 64
C, c = b**2, a**2
eps = F(1, 2**13)
K, L = 2**42, 2**36
alpha, beta = F(1, 2**65), F(1, 2**88)

assert F(1, 3) * a**2 / 8 >= eps
assert F(C, isqrt(n0)) <= eps / 4
assert (1-eps+eps/4)/(1-eps/4) <= 1-eps/2
assert 2 * (C/c)**2 * factorial(16) * 2**240 <= n0**5
assert 8 * C/eps**2 + 1 <= K
assert a/(4*8*b) >= F(1, 2**15)
assert 8*b*b * 2**15 <= 2**30
assert b * 2**29 <= L
assert a**2 - (b*L+2*b*b*K)*alpha >= F(1, 2**9)
assert F(K, n0) <= F(1, 2)
assert a**2 * alpha / 2 > 2*b*b*beta
print("outer placement: all rational and integer bounds passed")
