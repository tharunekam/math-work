"""Independent identity and rational-margin checks. No search over parameters."""

from fractions import Fraction as F

import sympy as sp

p, r, h, ell, k, q = sp.symbols('p r h ell k q')
A = h*p - ell
B = A - h
S = sum(p**j for j in range(5))
H = r**2 + r + 1
M = p**4 * r**2
g = B*S*H - A*M
d = B*p*r - A*(p-1)*(r-1)
J = B*H*p - A*r**2*(p-1)
P, Q = B*S, A*p**4
L = Q-P
G = Q-L*r
residuals = [
    d - A*(p-1) + ell*r,
    d*M - B*(r**3+p**5-1) - g*(p-1)*(r-1),
    J*p**4 - B*H - g*(p-1),
    L - (ell*(p**3+p**2+p+1)+h),
    G*r**2 - P - g*(r-1),
    G*(r+1) - L - g,
    (h**2*p**4 - B*A*(p-1)*(p+2))
    - h**2*(3*p**2-2*p)
    - (h*ell*(2*p-1)-ell**2)*(p-1)*(p+2),
]
n = (k+1)*q**9*M + (k-1)
sigma9 = sum(q**j for j in range(10))
g = k*q*S*H - (k+1)*(q-1)*M
residuals.append(g*sigma9 - (k+1)*M - (k-1)*q - q*(k*sigma9*S*H - n))
assert all(sp.expand(z) == 0 for z in residuals)

assert (12**2)*5 > 4*(13**2)
assert F(12, 13**2) < F(1, 10)
assert F(6, 16)*F(100, 99)**2 + 6*F(100, 99)**2/1024 < F(9, 10)
assert 3*F(101, 400)**2 + F(11, 5)*F(101, 400) + F(6, 5)*(F(1, 64)+F(1, 8*1024)) < 1
assert 4**5*8**3 < 1024**2
assert 3*6**3 < 26**2 and 4**5*12**3 < 18**5
assert (9*2*2)**3 < 1024**2 and F(18, 64) + F(4, 1024**2) < F(1, 2)
assert 20000**3 > 6*1024**4
print('Eight polynomial identities and all listed rational margins passed.')
