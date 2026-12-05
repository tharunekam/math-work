"""Compute both binary ranks for the translation-invariant affine parity test."""

import itertools
import json


def direction(a, b):
    return tuple(sorted((a, b, a ^ b)))


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length() - 1
            if top in pivots:
                row ^= pivots[top]
            else:
                pivots[top] = row
                break
    return len(pivots)


def check(d):
    n = 1 << d
    points = range(1, n)
    lines = sorted({direction(a, b) for a, b in itertools.combinations(points, 2)})
    ids = {line: 1 << i for i, line in enumerate(lines)}
    edge_image = rank(sum(1 << (v - 1) for v in line) for line in lines)
    parities = (ids[direction(a, b)] ^ ids[direction(a, c)] ^
                ids[direction(b, c)] ^ ids[direction(a ^ b, a ^ c)]
                for a, b, c in itertools.combinations(points, 3))
    tetra_rank = rank(parities)
    assert edge_image == n - 1 - d
    assert len(lines) == (n - 1) * (n - 2) // 6
    assert edge_image + tetra_rank == len(lines)
    return {"dimension": d, "vertices": n, "directions": len(lines),
            "compatible_dimension": edge_image, "obstruction_rank": tetra_rank}


if __name__ == "__main__":
    print(json.dumps([check(d) for d in range(1, 7)], indent=2))
