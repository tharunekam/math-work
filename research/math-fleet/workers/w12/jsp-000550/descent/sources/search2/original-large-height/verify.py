"""Check truncated contact equations exactly at non-diagonal grid points."""
from fractions import Fraction as Q
from math import comb, factorial, gcd, lcm, prod
import json


def product_coefficients(k, i):
    coeff = [1]
    for t in range(1, k + 1):
        gap = t - i
        nxt = [0] * (len(coeff) + 1)
        for q, val in enumerate(coeff):
            nxt[q] += gap * val
            nxt[q + 1] += val
        coeff = nxt
    return coeff


def kernel_vector(matrix):
    rows = [[Q(v) for v in row] for row in matrix]
    width = len(rows[0])
    pivots = []
    for col in range(width):
        start = len(pivots)
        pos = next((i for i in range(start, len(rows)) if rows[i][col]), None)
        if pos is None:
            continue
        rows[start], rows[pos] = rows[pos], rows[start]
        pivot = rows[start][col]
        rows[start] = [v / pivot for v in rows[start]]
        for i, row in enumerate(rows):
            if i != start and row[col]:
                factor = row[col]
                rows[i] = [x - factor * y for x, y in zip(row, rows[start])]
        pivots.append(col)
    free = next(c for c in range(width) if c not in pivots)
    x = [Q(0)] * width
    x[free] = Q(1)
    for i, c in enumerate(pivots):
        x[c] = -rows[i][free]
    denom = lcm(*(q.denominator for q in x))
    values = [int(v * denom) for v in x]
    assert all(sum(a*b for a, b in zip(row, values)) == 0 for row in matrix)
    return values


def contact(k, i, j, divisor):
    # h=4 and t=1 are the smallest bidegree instance of the general local construction.
    t, h, s = 1, 4, 8
    n, m = divisor - i, 3 * divisor - j
    assert n >= 0 and m >= n + k
    ratio = Q(prod(range(m + 1, m + k + 1)), prod(range(n + 1, n + k + 1)))
    b, a = ratio.numerator, ratio.denominator
    gn = [(x, y) for x in range(h + 1) for y in range(min(t, h - x) + 1)]
    qn = [(x, y) for x in range(s - 1) for y in range(s - 1 - x)]
    mn = [(x, y) for x in range(s) for y in range(s - x)]
    Ci = (-1) ** (i - 1) * factorial(i - 1) * factorial(k - i)
    lam = lcm(*range(1, k + 1))
    scale = Q(comb(k - 1, j - 1) * lam**s, Ci)
    terms = {}
    for index, coeffs, mul in [(0, product_coefficients(k, i), -b),
                               (1, product_coefficients(k, j), a)]:
        for u, coeff in enumerate(coeffs[:s]):
            key = (u, 0) if index == 0 else (0, u)
            terms[key] = terms.get(key, Q(0)) + scale * mul * coeff
    assert all(c.denominator == 1 for c in terms.values())
    assert len(mn) + 1 == len(gn) + len(qn)
    matrix = [[int(pair == (x, y)) for pair in gn] +
              [-int(terms.get((x-z, y-w), 0)) for z, w in qn] for x, y in mn]
    vector = kernel_vector(matrix)
    gs = vector[:len(gn)]
    assert any(gs)
    value = sum(a * (n+i)**x * (m+j)**y for a, (x, y) in zip(gs, gn))
    g = gcd(n+i, m+j)
    assert g == divisor and Ci * value % g**s == 0
    return value != 0


cases = nonzero = off_axis = 0
for k in [4, 5, 6, 7, 9]:
    for i, j in [(1, 2), (2, k-1), (k, 1), (k-1, k-1)]:
        for g in [15, 22]:
            nonzero += contact(k, i, j, g)
            cases += 1
            off_axis += j != i and j != k + 1 - i

dimensions = 0
for k in range(3, 181):
    for d in range(2, k + 1):
        h = d*d
        s = d*(h+1)-d*(d-1)//2-1
        assert 8 <= s <= k**3 and s == d*h-(d-1)*(d-2)//2
        assert s > (Q(d)-Q(1,2))*h > (Q(d)-Q(3,4))*(h+Q(1,10*k*k))
        assert Q(d-1,1)/(d-Q(3,4))+Q(1,5*d) < 1
        dimensions += 1
print(json.dumps(dict(contact_cases=cases, nonzero_evaluations=nonzero,
                      off_both_diagonals=off_axis, dimension_inequalities=dimensions),
                 sort_keys=True))
