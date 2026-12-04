"""Classify four-anchor edge masks up to relabeling for the four ratios."""
from collections import Counter
from itertools import combinations, permutations, product

from sympy import Poly, symbols


EDGES = tuple(combinations(range(4), 2))
PERMUTATIONS = tuple(permutations(range(4)))
X = symbols("x")


def canonical(mask):
    def relabel(p):
        return tuple(mask[EDGES.index(tuple(sorted((p[i], p[j]))))]
                     for i, j in EDGES)
    return min(map(relabel, PERMUTATIONS))


def determinant(a, b, c, d, e, f):
    h, k, ell = a + b - d, a + c - e, b + c - f
    return 8*a*b*c + 2*h*k*ell - 2*a*ell**2 - 2*b*k**2 - 2*c*h**2


def main():
    totals = []
    for relation in (X-2, X-3, X**2-4*X+1, X**2-3*X+1):
        modulus = Poly(relation, X)
        counts = Counter()
        for mask in product(range(2), repeat=6):
            values = [X if bit else 1 for bit in mask]
            if Poly(determinant(*values), X).rem(modulus).is_zero:
                counts[canonical(mask)] += 1
        totals.append(sum(counts.values()))
        print(relation, {''.join(map(str,k)): n for k,n in sorted(counts.items())})
    assert totals == [3, 10, 24, 12]


if __name__ == "__main__":
    main()
