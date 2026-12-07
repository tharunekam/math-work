"""Check the Cartesian shape count and the full line spectrum after projection."""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod
import json


def spectrum(points):
    pairs = Counter()
    for p, q in combinations(points, 2):
        difference = tuple(y - x for x, y in zip(p, q))
        pivot = next(i for i, x in enumerate(difference) if x)
        signed_gcd = reduce(gcd, difference) * (1 if difference[pivot] > 0 else -1)
        v = tuple(x // signed_gcd for x in difference)
        offsets = tuple(v[pivot] * x - a * p[pivot] for a, x in zip(v, p))
        pairs[v, offsets] += 1
    assert set(pairs.values()) <= {1, 3, 6}
    return Counter(pairs.values())


def shape(axis):
    a, b, c, d = axis
    forward = (Fraction(b - a, d - a), Fraction(c - a, d - a))
    backward = (1 - forward[1], 1 - forward[0])
    return min(forward, backward), 1 + int(forward == backward)


def formula(axes):
    n = prod(map(len, axes))
    classes = Counter(shape(a) for a in axes if len(a) == 4)
    total = sum((Fraction(n, h) * ((1 + Fraction(h, 4)) ** k - 1)
                 for (_, h), k in classes.items()), Fraction(0))
    assert total.denominator == 1
    return int(total)


def project(points, width):
    d = len(points[0])
    base = 2 * width**2 + 2
    image = [(sum(x * base**i for i, x in enumerate(p)),
              sum(x * base**(d*i) for i, x in enumerate(p))) for p in points]
    assert len(set(image)) == len(points)
    return image


def main():
    family = [(0, 1), (0, 1, 4), (0, 1, 2, 3), (1, 3, 5, 7),
              (0, 1, 3, 4), (0, 1, 2, 5), (0, 3, 4, 5), (0, 1, 3, 7)]
    cases = [axes for d in (1, 2, 3) for axes in combinations_with_replacement(family, d)]
    cases.extend([(family[2],)*4, (family[2], family[4], family[5], family[6]),
                  (family[0], family[2], family[4], family[1])])
    pairs = largest = 0
    for axes in cases:
        points = list(product(*axes))
        width = max(a[-1] - a[0] for a in axes)
        counts = spectrum(points)
        assert counts[6] == formula(axes)
        assert counts == spectrum(project(points, width))
        pairs += len(points) * (len(points) - 1) // 2
        largest = max(largest, len(points))
    print(json.dumps({"products": len(cases), "max_points": largest,
                      "pairs_before_projection": pairs, "pairs_after_projection": pairs,
                      "four_cube": formula((family[2],)*3), "four_fourth": formula((family[2],)*4),
                      "complete_spectra_agree": True}, indent=2))


if __name__ == "__main__":
    main()
