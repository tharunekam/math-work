"""Check the degree-eight witness on the original vertex set using bit masks."""
import json
from collections import Counter

FACETS_A = [86, 83, 114, 78, 27, 120, 108, 15]
LINK = [84, 22, 81, 67, 98, 50, 74, 26, 25, 88, 56, 100, 44, 13, 7]


def facets_of(face):
    return [face ^ (1 << i) for i in range(face.bit_length()) if face & (1 << i)]


def binary_rank(columns):
    pivots = {}
    for value in columns:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def check(members, vertices, marked):
    board = (1 << vertices) - 1
    dual = [board ^ face for face in members]
    degrees = Counter(ridge for face in dual for ridge in facets_of(face))
    rows = {ridge: i for i, ridge in enumerate(sorted(degrees))}
    columns = [sum(1 << rows[ridge] for ridge in facets_of(face)) for face in dual]
    primal_degrees = [sum(bool(face & (1 << v)) for face in members) for v in range(vertices)]
    k = dual[0].bit_count()
    assert len(set(members)) == len(members)
    assert all(face.bit_count() == k for face in dual)
    assert min(degrees.values()) >= 2
    assert binary_rank(columns) == len(members)
    assert primal_degrees[marked] == 8
    assert len(members) == 8 * k - 9
    return {"k": k, "facets": len(dual), "vertices": vertices,
            "binary_rank": binary_rank(columns), "ridge_degrees": dict(sorted(Counter(degrees.values()).items())),
            "primal_degrees": primal_degrees}


if __name__ == "__main__":
    marked = 7
    members = [255 ^ f for f in FACETS_A + [128 | ridge for ridge in LINK]]
    for vertices in range(8, 12):
        print(json.dumps(check(members, vertices, marked), sort_keys=True))
        members += [(face ^ (1 << marked)) | (1 << vertices)
                    for face in members if face & (1 << marked)]
