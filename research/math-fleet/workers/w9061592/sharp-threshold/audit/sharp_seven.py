"""Check a seven-point integer realization for the lower bound in Erdős107's eight-point leaf."""
from collections import Counter
from itertools import combinations
import json

POINTS = [(0, 0), (1, -4), (2, -3), (3, -1), (4, -4), (5, -1), (6, 0)]


def determinant(a, b, c):
    x, y = POINTS[a]
    u, v = POINTS[b]
    w, z = POINTS[c]
    return (u - x) * (z - y) - (w - x) * (v - y)


def hull(points):
    """Andrew's monotone chain, applied to the selected point indices in x order."""
    def half(ordered):
        chain = []
        for p in ordered:
            while len(chain) >= 2 and determinant(chain[-2], chain[-1], p) <= 0:
                chain.pop()
            chain.append(p)
        return chain
    return half(points)[:-1] + half(reversed(points))[:-1]


def verify():
    indices = tuple(range(len(POINTS)))
    triples = {p: determinant(*p) for p in combinations(indices, 3)}
    assert all(triples.values())
    changes = Counter()
    for four in combinations(indices, 4):
        signs = [triples[t] > 0 for t in combinations(four, 3)]
        assert any(signs)
        switches = sum(i != j for i, j in zip(signs, signs[1:]))
        assert switches <= 1
        changes[switches] += 1
    hull_sizes = Counter()
    for five in combinations(indices, 5):
        orientation = {t: triples[t] > 0 for t in combinations(five, 3)}
        assert any(len({s for (i, j, k), s in orientation.items() if j == middle}) == 2
                   for middle in five)
        assert not all(orientation.values())
        size = len(hull(five))
        assert size < 5
        hull_sizes[size] += 1
    return {
        "points": POINTS, "triples": len(triples),
        "minimum_absolute_determinant": min(abs(v) for v in triples.values()),
        "packet_sign_change_histogram": dict(sorted(changes.items())),
        "four_caps": 0, "five_cups": 0, "chord_homogeneous_fives": 0,
        "geometric_hull_cardinality_among_five_subsets": dict(sorted(hull_sizes.items())),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
