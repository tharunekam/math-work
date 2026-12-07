"""Direct all-M replay on the smallest strip, without modular or squarefree sieving."""
from fractions import Fraction
from math import isqrt
import json


def cube_root(n):
    lo, hi = 0, 1
    while hi**3 < n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 < n:
            lo = mid
        else:
            hi = mid
    return hi if hi**3 == n else None


D, E = 721, 35929
squares = []
columns = set()
for m in range(1, (E - 1) // 4 + 1):
    disc = 3 * m * (4 * D * E * (E - D) - m**3)
    if disc < 0 or isqrt(disc)**2 != disc:
        continue
    squares.append(m)
    for sign in (-1, 1):
        a2 = D**2 - D * m + m**2
        b2 = 2 * E * D + 2 * (E - D) * m + m**2
        slope = Fraction(b2 + sign * isqrt(disc), 2 * a2)
        if slope <= 1:
            continue
        # Scale the first root difference to 1.
        X = ((E - m) - (D + m) * slope) / (3 * m)
        if X <= 0:
            continue
        Y, Z = X + 1, X + slope
        scale_cubed = D / (Y**3 - X**3)
        u, v = cube_root(scale_cubed.numerator), cube_root(scale_cubed.denominator)
        if u is None or v is None:
            continue
        x, y, z = (t * Fraction(u, v) for t in (X, Y, Z))
        assert y**3 - x**3 == D and z**3 - x**3 == E
        assert (y - x) * (z - x) * (z - y) == m
        columns.add((str(x), str(y), str(z), m))

assert sorted(columns) == [('15', '16', '34', 342), ('2', '9', '33', 5208)]
print(json.dumps({'levels': (E-1)//4, 'square_discriminant_levels': squares,
                  'positive_rational_columns': sorted(columns)}, indent=2))
