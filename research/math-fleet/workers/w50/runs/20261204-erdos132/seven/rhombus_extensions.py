"""Exact extension codes at x=3 when the anchors have one long edge."""
from collections import Counter
from itertools import combinations, product

from sympy import Poly, gcd, symbols


def main():
    y = symbols("y")
    vertices = [(0, 0), (2, 0), (1, 3), (1, -3)]
    extras = set()
    for a, b, c, d in product([1, 3, y], repeat=4):
        shift = Poly(c+d-a-b-1, y)
        norm = Poly(3*(a-b+1)**2 + (d-c)**2 - 12*a, y)
        common = gcd(shift, norm)
        assert common, (a,b,c,d)
        for root in common.real_roots():
            if root > 3:
                assert root == 4, (a,b,c,d,root)
                def evaluate(expr):
                    return int(Poly(expr, y).eval(root))
                extras.add((evaluate(a-b+1), evaluate(d-c)))
    print("Possible extension coordinates:", sorted(extras))
    assert len(extras) == 6
    def dist12(p, q):
        return 3*(p[0]-q[0])**2 + (p[1]-q[1])**2
    spectra = Counter()
    for three in combinations(sorted(extras), 3):
        pairs = [dist12(p,q) for p,q in combinations(vertices+list(three), 2)]
        if max(pairs) <= 48:
            counts = Counter(pairs)
            assert set(counts) == {12,36,48}
            hist = tuple(counts[d] for d in (12,36,48))
            print(three, hist)
            spectra[hist] += 1
    assert spectra == {(12,6,3): 2}


if __name__ == "__main__":
    main()
