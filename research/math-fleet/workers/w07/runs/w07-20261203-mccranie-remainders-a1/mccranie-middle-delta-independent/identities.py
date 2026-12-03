"""Exact symbolic checks of the middle-order identities, separately from the sieve."""

import sympy as sp

p, q, r, k, a, b = sp.symbols('p q r k a b')
N = k + 1
A = N*(q-1)
B = k*q
F = 1+p+p**2+p**3+p**4
ell = p*q-N*(p+q-1)
d = A*(p-1)-ell*r
P = B*F
Q = A*p**4
L = Q-P
G = Q-L*r
H = r*r+r+1
g = P*H-Q*r*r
s9 = sum(q**j for j in range(10))
original = k*F*H*s9 - N*p**4*q**9*r*r - (k-1)
T = p+q-1
delta = b*q-a*p
J = a*b*(T+2)+(b-a)*delta-(a+b)**2*N
checks = [
    g*s9 - N*p**4*r*r - (k-1)*q - q*original,
    G*r*r - P - g*(r-1),
    G*(r+1)-L-g,
    Q-G*H+g*r,
    (p-1)*L - ell*p**4 - B,
    d*p**4 - B*r - (p-1)*G,
    d*L-A*B-ell*G,
    A*((p-1)*d*G-ell*B)-G*(d*d-ell*d+ell*ell)-ell*d*g,
    (a+b)**2*ell - T*J - (a+delta)*(b-delta),
]
assert all(sp.expand(expr)==0 for expr in checks)
print('Nine polynomial identities verified by independent exact expansion.')
