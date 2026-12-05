"""Exhaustive finite checks for the direction-profile inequalities, Q1 to Q3."""

import json
from functools import lru_cache
from itertools import combinations


@lru_cache(maxsize=None)
def exact_rank(matrix):
    rows = [list(row) for row in matrix]
    rank = 0
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[rank] = rows[rank], rows[pivot]
        for i in range(rank + 1, len(rows)):
            a, b = rows[rank][j], rows[i][j]
            rows[i] = [a * x - b * y for x, y in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def check(dimension):
    vertices = range(1 << dimension)
    directions = range(dimension)
    keys = [(x, i) for x in vertices for i in directions if not x & (1 << i)]
    indices = {k: pos for pos, k in enumerate(keys)}

    def edge(x, i):
        return 1 << indices[x & ~(1 << i), i]

    faces = [
        edge(x, i) | edge(x, j) | edge(x ^ (1 << i), j) | edge(x ^ (1 << j), i)
        for i, j in combinations(directions, 2) for x in vertices
        if not (x & ((1 << i) | (1 << j)))
    ]
    square_free = star_checks = block_checks = face_checks = 0
    for graph in range(1 << len(keys)):
        if any(graph & face == face for face in faces):
            continue
        square_free += 1
        for parity in (0, 1):
            roots = [x for x in vertices if x.bit_count() % 2 == parity]
            sites = [x for x in vertices if x.bit_count() % 2 != parity]
            for mask in range(1, 1 << dimension):
                block = [i for i in directions if mask & (1 << i)]
                paths = 0
                for v in roots:
                    selected = [i for i in block if graph & edge(v, i)]
                    d = len(selected)
                    paths += d * (d - 1) // 2
                    matrix = tuple(tuple(int(bool(graph & edge(v ^ (1 << i), j)))
                                         for j in selected) for i in selected)
                    assert all(matrix[i][i] == 1 for i in range(d))
                    assert all(matrix[i][j] * matrix[j][i] == 0
                               for i, j in combinations(range(d), 2))
                    s = exact_rank(matrix)
                    assert 2 * d <= s * (s + 1)
                    star_checks += 1

                capacities = []
                for x in sites:
                    h = sum(bool(graph & edge(x, i)) for i in block)
                    capacities.append(h * (len(block) - h))
                assert paths <= sum(capacities)
                block_checks += 1

        for i, j in combinations(directions, 2):
            both_dirs = [k for k in keys if k[1] in {i, j}]
            def swap(x):
                return (x ^ (1 << i) ^ (1 << j)
                        if bool(x & (1 << i)) != bool(x & (1 << j)) else x)
            retained = mismatch = 0
            for x, a in both_dirs:
                current = bool(graph & edge(x, a))
                reflected = bool(graph & edge(swap(x), j if a == i else i))
                retained += current
                mismatch += current != reflected
            bad = sum(
                bool(graph & edge(x, i)) != bool(graph & edge(x, j))
                for x in vertices if swap(x) == x
            )
            assert mismatch == 2 * bad
            assert 2 * retained <= (1 << dimension) + mismatch
            face_checks += 1
    return dict(dimension=dimension, spanning_subgraphs=1 << len(keys),
                square_free=square_free, star_checks=star_checks,
                block_checks=block_checks, transposition_checks=face_checks)


if __name__ == "__main__":
    for n in (1, 2, 3):
        print(json.dumps(check(n), sort_keys=True))
