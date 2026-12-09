"""Polynomial identities and rational constant margins for the independent audit."""

from fractions import Fraction as F

import sympy as sp

p, r, q, k, h, ell = sp.symbols("p r q k h ell")
N = k + 1
sigma9 = sum(q**i for i in range(10))
phi = lambda x: x**2 + x + 1
M = p**2 * r**2
S = phi(p) * phi(r)
A = N * (q - 1)
B = k * q
g = B * S - A * M
original = k * sigma9 * S - N * q**9 * M - (k - 1)
assert sp.expand(g * sigma9 - N*M - (k-1)*q - q*original) == 0

D = N * q**9 * p**2 - k * sigma9 * phi(p)
pair = N * (q + p - 1) - q * p
assert sp.expand(pair*q**9*p**2 - k*(q**10+p**3-1) + D*(q-1)*(p-1)) == 0

# Parameterize A, B by h and ell. Neither the original equation nor primality
# enters the following checks, so each identity holds in the polynomial ring.
A = h*p - ell
B = A - h
d = B*p*r - A*(p-1)*(r-1)
g = B*S - A*M
L = A*p**2 - B*phi(p)
G = A*p**2 - L*r
w = p + r - 1
j = h**2*w - (B+2*h)*d - 3*B*h
E = (B-h)*G - ell**2
residuals = [
    d - A*(p-1) + ell*r,
    L - ell*(p+1) - h,
    G*r**2 - B*phi(p) - g*(r-1),
    G*(r+1) - L - g,
    d*M - B*(r**3 + p**3 - 1) - g*(p-1)*(r-1),
    j*w - 3*B*h + d**2 + h*g,
    (p+1)*E - d*G - (h+g-3*G)*ell + 2*h*G,
]
assert all(sp.expand(residual) == 0 for residual in residuals)
print("Verified 9 polynomial identities by exact expansion.")

margins = [
    (F(4, 9)**2 / 3, F(1, 3)**2),
    (F(16, 81)**2 / 3, F(1, 8)**2),
    (F(9, 8)**3, F(2)),
    (F(2, 81), F(1, 32)),
    (F(9, 8)**2, F(3)),
    (1+F(1, 13)+F(1, 13**2), F(9, 8)),
    (F(9, 8) / (1-F(1, 96)), F(5, 4)),
    (1+F(1, 8**3)+F(1, 32*8), F(33, 32)),
    (F(4, 5), F(8, 9) * F(32, 33)**2),
    (F(1, 2), 1-F(1, 13)-F(11, 32)),
    (F(165, 128)**2, F(3)),
    (F(25, 16*27), F(1, 16)),
    (F(25, 4*27), F(1, 4)),
]
assert all(left < right for left, right in margins)
assert 3*F(1, 16) + 2*F(5, 32) == F(1, 2)
print("Verified 13 rational margins and the final lower endpoint.")
