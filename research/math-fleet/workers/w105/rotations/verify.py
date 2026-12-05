"""Check the finite-height rotation obstruction with exact integer arithmetic."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt

BOUND = 30
R = 257
X = (1, R, (R * R - 5) // 4, 2 * R**3)
Y = (1, 1, X[2] + 2, X[3])


def pair_rows(d):
    pairs = defaultdict(list)
    for a in range(-d, d + 1):
        for b in range(-d, d + 1):
            total = a * a + b * b
            if total <= d * d:
                pairs[total].append((a, b))
    for total, first in pairs.items():
        for a, b in first:
            for c, e in pairs.get(d * d - total, ()):
                yield (a, b, c, e)


def square_root_rows(d):
    for a in range(-d, d + 1):
        remainder = d * d - a * a
        for b in range(-isqrt(remainder), isqrt(remainder) + 1):
            rest = remainder - b * b
            for c in range(-isqrt(rest), isqrt(rest) + 1):
                end = rest - c * c
                e = isqrt(end)
                if e * e == end:
                    yield (a, b, c, e)
                    if e:
                        yield (a, b, c, -e)


def check(r, x, y):
    assert all(r % k for k in range(2, isqrt(r) + 1))
    squared_norm = lambda v: sum(a * a for a in v)
    assert squared_norm(x) % 8 == 7
    assert squared_norm(x) == squared_norm(y) and gcd(*x) == 1
    counts = dict(primitive=0, axis=0, integral=0, zero=0, smooth=0)
    for d in range(1, BOUND + 1):
        rows = set(pair_rows(d))
        assert rows == set(square_root_rows(d))
        jacobi = 8 * sum(j for j in range(1, d * d + 1) if d * d % j == 0 and j % 4)
        assert len(rows) == jacobi
        for row in rows:
            if gcd(d, *row) != 1:
                continue
            counts['primitive'] += 1
            if row[1:] == (0, 0, 0):
                counts['axis'] += 1
                continue
            numerator = sum(v * coord for v, coord in zip(row, x))
            if numerator % d:
                continue
            value = abs(numerator) // d
            counts['integral'] += 1
            if not value:
                counts['zero'] += 1
                continue
            for prime in (2, 3, 5):
                while value % prime == 0:
                    value //= prime
            if value == 1:
                counts['smooth'] += 1
    assert counts['axis'] == 2 and counts['smooth'] == 0
    # A rational reflection of greater denominator reaches the displayed solution.
    h = (r - 1)**2 + 4
    c = Fraction(4 - (r - 1)**2, h)
    s = Fraction(4 * (r - 1), h)
    assert c*c + s*s == 1
    assert (x[0], c*x[1] + s*x[2], s*x[1] - c*x[2], x[3]) == y
    print('input', x, 'represented by', y, 'squared norm', squared_norm(x))
    print('denominators 1 through', BOUND, counts)
    print('reflecting two-coordinate block', c, s, s, -c)


if __name__ == '__main__':
    check(R, X, Y)
    r = 10007
    z = (r*r - 5) // 4
    w = r*r + 1
    check(r, (1, r, z, w), (1, 1, z + 2, w))
