from hashlib import sha256
from fractions import Fraction
from math import gcd, prod


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    sign = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            sign = -sign
        p += 1
    return -sign if n > 1 else sign


def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


qs = (7, 11, 13, 49, 77, 91, 121, 143, 343, 539, 1001)
rows = 0
values = []
for d in (1, 3, 5, 15):
    for q in qs:
        ds = divisors(q)
        v = sum(gcd(i, q) == 1 for i in range(1, q + 1))
        assert sum(e * mobius(q // e) for e in ds) == v
        num = prod(lucas(d * e) for e in ds if mobius(q // e) == 1)
        den = prod(lucas(d * e) for e in ds if mobius(q // e) == -1)
        quotient, remainder = divmod(num, den)
        assert remainder == 0 and quotient > 0
        assert quotient * 1000 ** (d * v) < 2 * 1619 ** (d * v)
        assert v ** 10 >= q ** 9
        values.append((d, q, hex(quotient)))
        rows += 1
print('primitive Lucas quotient rows', rows)
print('quotient digest', sha256(repr(sorted(values)).encode()).hexdigest())

# Exact base comparisons for the all-support-size probability bound.
assert 6 ** 10 > 7 ** 9
assert 17 ** 10 < 2 * 16 ** 10
assert 1619 ** 10 < 2 ** 7 * 1000 ** 10
assert Fraction(2, 5) / (1 - Fraction(2, 5) ** 2) == Fraction(10, 21)
for t in range(16, 1001):
    assert t ** 10 <= 8 ** 10 * 2 ** t
print('logarithmic bound comparisons', 985)

# Direct quarter-density rule for two-support squarefree cycles.
L = 1812
V = (L - 1) ** 2
B = L * L * V // 3
assert B * 1000 ** 60 * V ** 8 > 1619 ** 60 * (V + 1) ** 8
assert V >= 8
print('quarter rule', L, V, B)

thresholds = []
for E in range(1, 101):
    z = sum((Fraction(1, i + j) for i in range(1, E + 1) for j in range(1, E + 1)), Fraction())
    k = (24 * z.numerator + z.denominator - 1) // z.denominator
    assert z <= Fraction(3 * E, 2) - sum((Fraction(1, i) for i in range(1, E + 1)), Fraction())
    assert k <= 36 * E
    if E <= 5:
        thresholds.append(k)
print('cycle thresholds for E=1..5', thresholds)
print('power-cycle budget checks', 100)
