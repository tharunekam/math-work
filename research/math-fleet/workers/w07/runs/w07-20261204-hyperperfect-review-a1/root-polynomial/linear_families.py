"""Search an explicitly delimited algebraic ansatz, not all hyperperfect integers.

Every slope is a positive half-integer strictly larger than 1; offsets may be
arbitrary complex numbers during elimination. The two squared factors may
interchange. A nontrivial elimination result requires separate interpretation.
"""

from fractions import Fraction
from itertools import permutations
import json
import time
import sympy as s

k, b, d, f = s.symbols('k b d f')
triples = set()
for A in range(3, 7):
    residual = Fraction(1, 2) - Fraction(1, A)
    for B in range(A, (2 / residual).__floor__() + 1):
        remaining = residual - Fraction(1, B)
        if remaining > 0:
            C = 1 / remaining
            if C.denominator == 1 and C >= B:
                triples.add((A, B, int(C)))
assignments = sorted({(A, B, C) for triple in triples
                      for A, B, C in permutations(triple) if A <= B})
print(json.dumps({'scope':'linear half-integer slopes; square,square,Euler exponents 2,2,1',
                  'unordered_doubled_slopes':sorted(triples),
                  'assignments':assignments}), flush=True)

for A, C, E in assignments:
    started = time.monotonic()
    a, c, e = map(lambda t: s.Rational(t, 2), (A, C, E))
    p, r, q = a*k+b, c*k+d, e*k+f
    poly = s.Poly(s.expand(k*(p*p+p+1)*(r*r+r+1)*(q+1)
                          -(k+1)*p*p*r*r*q-k+1), k)
    assert poly.nth(5) == 0
    f_value = s.solve(poly.nth(4), f)[0]
    remaining = [s.Poly(s.cancel(poly.nth(j).subs(f,f_value)).as_numer_denom()[0], b, d)
                 for j in range(4)]
    basis = s.groebner(remaining, b, d, order='lex')
    print(json.dumps({'doubled_slopes':[A,C,E],
                      'forced_Euler_offset':str(f_value),
                      'groebner_basis':[str(g.as_expr()) for g in basis.polys],
                      'inconsistent':list(basis)==[1],
                      'seconds':round(time.monotonic()-started,4)}), flush=True)
