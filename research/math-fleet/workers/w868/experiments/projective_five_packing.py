"""Exhaustively check the ordered (++-++) layer in the ten coordinates sufficient for a K4."""
from itertools import combinations
import json

WORD = (1, 1, 2, 1, 1)
DIMENSION = 10


def negative(vector):
    return tuple((-v) % 3 for v in vector)


def minus(left, right):
    return tuple((x - y) % 3 for x, y in zip(left, right))


def positive(support):
    vector = [0] * DIMENSION
    for i, coefficient in zip(support, WORD):
        vector[i] = coefficient
    return tuple(vector)


def run():
    # Translating the first clique vertex to zero makes every other vertex a generator.
    # Each active coordinate distinguishes at least three of the six unordered pairs.
    # Their total distance is 6*5 = 30, so at most ten coordinates need be retained.
    positives = [positive(s) for s in combinations(range(DIMENSION), len(WORD))]
    neighbours = positives + [negative(v) for v in positives]
    generators = set(neighbours)
    links = [set() for _ in neighbours]
    for j, right in enumerate(neighbours):
        for i in range(j):
            if minus(neighbours[i], right) in generators:
                links[i].add(j)
                links[j].add(i)
    triangle_in_link = next(((i, j, k) for i, row in enumerate(links)
                             for j in sorted(row) if i < j
                             for k in sorted(row & links[j]) if j < k), None)
    assert triangle_in_link is None
    u, v, w = (positive(s) for s in ((2, 3, 4, 5, 6), (0, 1, 2, 3, 4), (0, 1, 3, 5, 6)))
    assert minus(w, v) == u
    assert len({u, v, w, negative(u), negative(v), negative(w)}) == 6
    return {
        "dimension_bound": DIMENSION,
        "positive_words": len(positives),
        "neighbours_of_zero": len(neighbours),
        "link_edges": sum(map(len, links)) // 2,
        "link_triangles": 0,
        "projective_face_supports_zero_based": [[i for i, x in enumerate(a) if x] for a in (u, v, w)],
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
