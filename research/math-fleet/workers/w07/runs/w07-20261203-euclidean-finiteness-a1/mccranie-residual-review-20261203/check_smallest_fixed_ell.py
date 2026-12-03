"""Verify the normalized identity and the monic-polynomial separation."""
from fractions import Fraction as Q

import sympy as sp


p, z, D, L, E, G, X = sp.symbols('p z D L E G X', nonzero=True)
original = E * p * (p - 1) - (L * (D*p) * (3*p+1) + (D*p)*(z*p)
                              + (z*p)*L*(2*p-1) - L**2 - L*G)
scaled = E * (1-1/p) - ((3+1/p)*L*D + z*D + (2-1/p)*L*z - (L**2+L*G)/p**2)
assert sp.expand(original - p**2 * scaled) == 0

polynomial = X**3 + 3*L*X**2 + 2*L**2*X - L*E
assert sp.expand(polynomial - L * (3*X**2 + X**3/L + 2*L*X - E)) == 0
assert sp.expand(G**3 * polynomial.subs(X, L**2/G)) == L**6 + 3*G*L**5 + 2*G**2*L**4 - G**3*L*E
assert Q(200, 9) < 25
assert Q(5, 4) / Q(9, 10)**2 < 2
assert Q(1024, 30) - Q(1, 5) - Q(2, 1024) - Q(1, 1024**2) > 0
print('Three symbolic identities and three rational margins passed.')
