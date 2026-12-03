"""Exact small-instance test of Wästlund (41), using rational arithmetic."""
from fractions import Fraction as F
from functools import reduce
from math import gcd, lcm, prod
import json
from pathlib import Path


def value(k, m, n, t):
    """L[k,k] via equation (41). Terms outside the triangular array vanish."""
    table = {(0, 0): F(1)}
    for i in range(1, k + 1):
        for j in range(i + 1):
            h = n - k + i
            x = F(0)
            if j < i:
                x += table[i - 1, j] / (m - j)
            if j:
                x += F((i - j + 1)*t, h) * table[i, j - 1]
                x += table[i - 1, j - 1]
            if j < i:
                x /= 1 - F((i - j)*t, (m - j)*h)
            table[i, j] = x
    return table[k, k]


def denominator(k, m, n, t):
    return prod(1 - F((k - i - j)*t, (m - i)*(n - j))
                for i in range(k) for j in range(k - i))


def disk_polynomial(k, m, n):
    """Recover the numerator at the proven degree, and scale z = (mn/k) u."""
    d = k*(k - 1)//2
    v = [value(k, m, n, -j)*denominator(k, m, n, -j) for j in range(d + 2)]
    coeff = [F(0)]*(d + 1)
    basis = [F(1)]
    for j in range(d + 1):
        for i, b in enumerate(basis):
            coeff[i] += v[0]*b
        v = [b - a for a, b in zip(v, v[1:])]
        # Newton interpolation at nodes 0,-1,-2,... has basis binomial(-z,j).
        basis = [(-j*a-b)/(j+1) for a,b in
                 zip(basis + [F(0)], [F(0)] + basis)]
    assert v == [F(0)] and coeff[0] == 1 and coeff[-1] != 0
    radius = F(m*n, k)
    return [a*radius**i for i, a in enumerate(coeff)]


def schur(coeff):
    """Leading-first Schur test on the reversed scaled polynomial."""
    den = reduce(lcm, (c.denominator for c in coeff), 1)
    a = [int(c*den) for c in coeff]
    margins = []
    while len(a) > 1:
        f, b = a[0], a[-1]
        if abs(b) >= abs(f):
            return False, margins
        margins.append(1 - F(abs(b), abs(f)))
        u = [f*x - b*y for x, y in zip(a[:-1], list(reversed(a))[:-1])]
        g = reduce(gcd, u)
        a = [v//g for v in u]
    return True, margins


if __name__ == '__main__':
    examples = [(1, 3, 7), (2, 2, 2), (2, 5, 9), (3, 3, 3),
                (4, 4, 4), (5, 5, 5), (5, 5, 16), (5, 8, 23),
                (6, 6, 6), (6, 6, 19), (6, 9, 31),
                (7, 7, 7), (7, 7, 20), (8, 8, 8), (8, 8, 17),
                (9, 9, 9), (10, 10, 17), (12, 12, 16), (16, 16, 16)]
    results = []
    for k, m, n in examples:
        coeff = disk_polynomial(k, m, n)
        if k == 2:
            assert coeff == [1, F(-1, 2)]
        success, margins = schur(coeff)
        row = {'k': k, 'm': m, 'n': n, 'degree': len(coeff) - 1,
               'closed_disk_certificate': success, 'strict_schur_steps': len(margins),
               'normalized_numerator': [str(c) for c in coeff]}
        results.append(row)
        print(k, m, n, success, len(margins), flush=True)
    Path(__file__).with_suffix('.json').write_text(json.dumps(results, indent=2) + '\n')
