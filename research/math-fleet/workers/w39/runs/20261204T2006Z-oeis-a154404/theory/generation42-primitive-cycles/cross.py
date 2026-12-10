from hashlib import sha256
from fractions import Fraction
from math import gcd
from sympy import Poly, cyclotomic_poly, symbols

# Independent homogeneous cyclotomic evaluation in Z[alpha], alpha^2=alpha+1.
def mul(a, b):
    x, y = a
    z, w = b
    return x*z + y*w, x*w + y*z + y*w


def power(a, n):
    r = (1, 0)
    while n:
        if n & 1:
            r = mul(r, a)
        a = mul(a, a)
        n //= 2
    return r


x = symbols('x')
qs = (7, 11, 13, 49, 77, 91, 121, 143, 343, 539, 1001)
rows = 0
values = []
for q in qs:
    coeff = [int(c) for c in Poly(cyclotomic_poly(q, x), x).all_coeffs()]
    v = len(coeff) - 1
    assert v == sum(gcd(i, q) == 1 for i in range(1, q + 1))
    for d in (1, 3, 5, 15):
        a = power((0, 1), 2*d)
        r = (0, 0)
        for c in coeff:
            u, w = mul(r, a)
            r = (u+c, w)
        # alpha^(-1)=alpha-1.
        u, w = mul(r, power((-1, 1), d*v))
        assert w == 0 and u > 0
        # Direct exact rational Binet comparison.
        assert u * 1000 ** (d*v) < 2 * 1619 ** (d*v)
        assert v ** 10 >= q ** 9
        values.append((d, q, hex(u)))
        rows += 1
print('homogeneous cyclotomic rows', rows)
print('quotient digest', sha256(repr(sorted(values)).encode()).hexdigest())

# Check the same finite threshold without division or rounded B.
L = 1812
V = (L-1)**2
assert L**2 * V * 1000**60 * V**8 > 3 * 1619**60 * (V+1)**8
assert 2 * 16**10 > 17**10 and 7**9 < 6**10
assert 2**7 * 1000**10 > 1619**10
print('quarter rule cross comparison', L)

# Independent shell/multiplicity evaluation for repeated-power cycles.
thresholds = []
for E in range(1, 101):
    z = sum((Fraction(min(s-1, 2*E+1-s), s) for s in range(2, 2*E+1)), Fraction())
    k = -(-24*z.numerator // z.denominator)
    assert k <= 36*E
    if E <= 5:
        thresholds.append(k)
print('cycle thresholds for E=1..5', thresholds)
print('power-cycle cross checks', 100)
