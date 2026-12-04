"""Exact four-anchor search for a hypothetical seven-site failure of Erdős 132.

Run with Python 3 and SymPy.  The only integer labels used below are the
indices 0,1,2 of squared distances 1,x,y.  All metric tests are exact.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from sympy import QQ, sqrt
from sympy.polys.rings import ring


def search_triangle(polynomials, y, x, triangle):
    one = polynomials.one
    lengths = (one, x, y)
    a, b, c = (lengths[i] for i in triangle)
    off = a + b - c
    det = 4 * a * b - off**2
    assert det != 0

    def norm(h):
        u, v = h
        return 2 * b * u**2 - 2 * off * u * v + 2 * a * v**2

    @lru_cache(maxsize=None)
    def normalize(equation):
        if not equation:
            return equation
        # Dividing these factors preserves roots with three distinct,
        # positive squared distances.
        for excluded in (y, y - one, y - x):
            while equation.rem(excluded) == 0:
                equation = equation.exquo(excluded)
        return equation.monic()

    @lru_cache(maxsize=None)
    def intersect(first, second):
        if first == second or not second:
            return first
        if not first:
            return second
        return first.gcd(second).monic()

    codes = []
    vectors = []
    locus = []
    for code in product(range(3), repeat=3):
        d0, d1, d2 = (lengths[i] for i in code)
        h = (d0 + a - d1, d0 + b - d2)
        equation = normalize(norm(h) - 2 * det * d0)
        if equation != one:
            codes.append(code)
            vectors.append(h)
            locus.append(equation)

    @lru_cache(maxsize=None)
    def pair_options(i, j):
        delta = tuple(v - w for v, w in zip(vectors[i], vectors[j]))
        n = norm(delta)
        return [(label, eq) for label, length in enumerate(lengths)
                if (eq := normalize(n - 2 * det * length)) != one]

    histograms = Counter()

    def visit(chosen, lo, condition, labels):
        if labels.count(2) > 5:
            return
        if len(chosen) == 4:
            counts = tuple(labels.count(k) for k in range(3))
            assert sum(counts) == 21
            if counts[2] >= 1:
                histograms[counts] += 1
            return
        for j in range(lo, len(codes)):
            if j in chosen:
                continue
            cond = intersect(condition, locus[j])
            if cond == one:
                continue
            options = [(cond, ())]
            for i in chosen:
                options = [(new_cond, edge_labels + (label,))
                           for current, edge_labels in options
                           for label, eq in pair_options(i, j)
                           if (new_cond := intersect(current, eq)) != one]
                if not options:
                    break
            for current, edge_labels in options:
                visit(chosen + (j,), j + 1, current, labels + codes[j] + edge_labels)

    # The fourth anchor has no y-edge to the first three. Only the three
    # sites appended after it are required to have increasing code indices.
    for i, code in enumerate(codes):
        if 2 not in code:
            visit((i,), 0, locus[i], triangle + code)
    return histograms


def main():
    ratios = [(QQ, 2), (QQ, 3), (QQ.algebraic_field(sqrt(3)), 2 + sqrt(3)),
              (QQ.algebraic_field(sqrt(5)), (3 + sqrt(5)) / 2)]
    total = Counter()
    for field, value in ratios:
        polys, y = ring("y", field)
        x = polys(field.convert(value))
        histograms = Counter()
        for triangle in combinations_with_replacement(range(2), 3):
            histograms.update(search_triangle(polys, y, x, triangle))
        print(f"x = {value}: {sorted(histograms.items())}", flush=True)
        total.update(histograms)
    assert total[(12, 6, 3)] > 0, "missing centered regular hexagon"
    forbidden = {h: k for h, k in total.items() if h[0] >= 8 and h[1] >= 8}
    print(f"Forbidden histograms: {forbidden}")
    assert not forbidden


if __name__ == "__main__":
    main()
