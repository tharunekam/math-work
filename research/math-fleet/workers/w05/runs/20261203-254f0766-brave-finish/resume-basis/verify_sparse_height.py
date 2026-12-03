"""Verify the rational room bounds for arbitrary-height dyadic rays with s >= 10h."""
from fractions import Fraction
from math import comb, isqrt


def ball(s, radius):
    return sum(comb(s, i) for i in range(radius + 1))


def residuals(s, h):
    # At most two B coins remain after removing the chosen center, since n < 4B.
    return sum(ball(s, h - 1 - copies) for copies in range(3))


def atomic_charge(j):
    h = j // 9
    s = j + h
    centers = (1 + isqrt(1 + 48 * (1 << s))) // 2
    return Fraction(centers * residuals(s, h) + (1 << (h - 1)), 1 << s)


def tail_charge(h, r):
    j = 9 * h + r
    s = j + h
    return Fraction(4 * residuals(s, h), 1 << (s // 2)) + Fraction(1, 1 << (j+1))


def polynomial_tail(poly, start, degree):
    # Sum_{s>=start} P(s) / 2^s = 2^{1-start} sum_i (Delta^i P)(start).
    layer = [poly(start + i) for i in range(degree + 1)]
    numerator = 0
    while layer:
        numerator += layer[0]
        layer = [b - a for a, b in zip(layer, layer[1:])]
    return Fraction(numerator, 1 << (start - 1))


def main():
    ratio = Fraction(9, 8) * Fraction(1018, 98) * Fraction(10, 9)**9 / 32
    assert ratio < Fraction(19,20)
    partial = sum((atomic_charge(j) for j in range(45,900)), Fraction())
    geometric = 20 * sum((tail_charge(100,r) for r in range(9)), Fraction())
    assert partial + geometric < Fraction(468,1000)
    # Existing rank-three and rank-four fixed shifts are 73 and 1189.
    # M3 and M4 include every residual, including a carry to 2B.
    def m3(s): return ball(s + 1,2) + 1
    def m4(s): return ball(s + 1,3) + s + 2
    def p3(s): return 76 + 2 * m3(s)**2
    def p4(s): return 1196 + 2 * m4(s)**2
    exit3 = polynomial_tail(p3,40,4)
    exit4 = polynomial_tail(p4,40,6)
    assert exit3 + exit4 < Fraction(1,1000)
    assert partial + geometric + exit3 + exit4 < Fraction(469,1000)
    print('Sparse-height charges through j=899',partial)
    print('Tail from j=900 upper bound',geometric)
    print('These sum to less than 117/250, decimal',float(partial+geometric))
    print('Rank-three reserve from s=40',exit3)
    print('Rank-four reserve from s=40',exit4)
    print('Full rational upper bound',partial+geometric+exit3+exit4)
    print('Upper bound relative to B',float(partial+geometric+exit3+exit4))

if __name__ == '__main__':
    main()
