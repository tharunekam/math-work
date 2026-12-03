"""Symbolic identity and exact margins in the Euclidean-chain proof."""
from fractions import Fraction as Q

import sympy as sp


h, ell, p, r = sp.symbols('h ell p r')
A = h * p - ell
d = A * (p - 1) - ell * r
G = A * p**4 - (ell * (p**3 + p**2 + p + 1) + h) * r
E = h**2 - (p + 2) * ell * d
right = ell * d * (3 * p + 1) + d * h + h * ell * (2 * p - 1) - ell**2 - ell * G
assert sp.expand(E * p * (p - 1) - right) == 0

P = 1024
assert (1 - Q(1, P))**2 - Q(1, 3 * P) > Q(9, 10)
assert Q(125, 81) * Q(11, 20)**2 < Q(1, 2)
assert (Q(P, 4) + Q(1, 20)) / (P - 1) < Q(251, 1000)
assert Q(251, 1000) * (3 + Q(1, P)) < Q(754, 1000)
assert Q(754, 1000) + Q(251, 2000) + Q(1, 2000) < 1
assert Q(754, 1000) + Q(251, 6000) + Q(251, 2000) < 1
print('Euclidean identity and six exact margins passed.')
