"""Enumerate least binary-even tetrahedral families with ternary-independent boundaries."""
from collections import Counter
from itertools import combinations
import argparse
import json


def ternary_add(first, second):
    """Add vectors stored by separate bitmaps of their +1 and -1 coordinates."""
    a, b = first
    c, d = second
    positive = (a & ~(c | d)) | (c & ~(a | b)) | (b & d)
    negative = (b & ~(c | d)) | (d & ~(a | b)) | (a & c)
    return positive, negative


def enumerate_cycles(vertex_limit, facet_limit):
    vertices = range(vertex_limit)
    tops = sorted(sum(1 << v for v in t) for t in combinations(vertices, 4))
    sides = {t: [t ^ (1 << v) for v in vertices if t >> v & 1] for t in tops}
    triangles = sorted(set().union(*sides.values()))
    row_index = {triangle: i for i, triangle in enumerate(triangles)}
    cofaces = {r: [t for t in tops if r & t == r] for r in triangles}
    vectors = {
        t: (sum(1 << row_index[r] for r in sides[t][::2]),
            sum(1 << row_index[r] for r in sides[t][1::2]))
        for t in tops
    }
    pivots = {}
    active = []
    blocked = set()
    odd = set()
    visits = 0
    dependent = 0
    closed = []

    def add(t):
        nonlocal dependent
        positive, negative = vectors[t]
        while positive | negative:
            row = (positive | negative).bit_length() - 1
            lead_positive = (positive >> row) & 1
            if row not in pivots:
                pivots[row] = (positive, negative) if lead_positive else (negative, positive)
                active.append(t)
                odd.symmetric_difference_update(sides[t])
                return row
            plus, minus = pivots[row]
            correction = (minus, plus) if lead_positive else (plus, minus)
            positive, negative = ternary_add((positive, negative), correction)
        dependent += 1
        return None

    def descend(n):
        nonlocal visits
        visits += 1
        if not odd:
            degrees = Counter(v for t in active for v in vertices if t >> v & 1)
            if min(degrees.values()) >= 6:
                closed.append(tuple(active))
            return
        left = facet_limit - len(active)
        if not left or len(odd) > 4 * left:
            return
        degrees = [sum(t >> v & 1 for t in active) for v in range(n)]
        if sum(max(6 - degree, 0) for degree in degrees) > 4 * left:
            return
        # Existing labels plus a single representative for the fresh-vertex orbit.
        mask_bound = 1 << min(n + 1, vertex_limit)
        shortest = None
        for face in sorted(odd):
            candidates = [t for t in cofaces[face]
                          if t < mask_bound and t not in active and t not in blocked]
            if not candidates:
                return
            if shortest is None or len(candidates) < len(shortest):
                shortest = candidates
        for tetrahedron in shortest:
            row = add(tetrahedron)
            if row is not None:
                descend(max(n, tetrahedron.bit_length()))
                odd.symmetric_difference_update(sides[tetrahedron])
                active.pop()
                del pivots[row]
            blocked.add(tetrahedron)
        blocked.difference_update(shortest)

    add(15)  # Relabel an arbitrary first tetrahedron as 0,1,2,3.
    descend(4)
    return {
        "ambient": vertex_limit, "cap": facet_limit, "visits": visits,
        "dependent": dependent, "even": len(closed), "one": closed[0] if closed else None,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vertices", type=int)
    parser.add_argument("facets", type=int)
    args = parser.parse_args()
    print(json.dumps(enumerate_cycles(args.vertices, args.facets)))
