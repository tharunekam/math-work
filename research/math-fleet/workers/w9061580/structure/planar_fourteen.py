"""Verify a sharp geometric lower witness for the 15-label Erdős 107 step."""
from itertools import combinations
import json

HEIGHTS = (0, 3, 5, 6, 26, 28, 29, 34, 35, 37, 108, 109, 111, 114)
POINTS = tuple(enumerate(HEIGHTS))


def turn(a, b, c):
    ax, ay = a
    bx, by = b
    cx, cy = c
    return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)


def hull_size(points):
    def half(order):
        result = []
        for point in order:
            while len(result) > 1 and turn(result[-2], result[-1], point) <= 0:
                result.pop()
            result.append(point)
        return result
    return len(half(points)) + len(half(reversed(points))) - 2


def check():
    starts = {True: set(), False: set()}
    signs = [turn(*triple) for triple in combinations(POINTS, 3)]
    assert all(signs)
    for chain in combinations(POINTS, 4):
        s, t = (turn(*chain[i:i+3]) > 0 for i in range(2))
        if s == t:
            starts[s].add((chain[0][0], chain[-1][0]))
    shared = starts[True] & starts[False]
    assert not shared
    fives = list(combinations(POINTS, 5))
    for chain in fives:
        directions = {turn(*chain[i:i+3]) > 0 for i in range(3)}
        assert len(directions) == 2
    sixes = list(combinations(POINTS, 6))
    hulls = [hull_size(chain) for chain in sixes]
    assert max(hulls) < 6
    return {
        "points": POINTS,
        "triples": len(signs),
        "counterclockwise": sum(s > 0 for s in signs),
        "clockwise": sum(s < 0 for s in signs),
        "positive_four_chain_endpoint_pairs": len(starts[True]),
        "negative_four_chain_endpoint_pairs": len(starts[False]),
        "opposite_four_chains_sharing_endpoints": len(shared),
        "five_subsets_checked": len(fives),
        "monochromatic_five_chains": 0,
        "six_subsets_checked": len(sixes),
        "convex_six_subsets": hulls.count(6),
        "hull_histogram": {k: hulls.count(k) for k in sorted(set(hulls))}
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
