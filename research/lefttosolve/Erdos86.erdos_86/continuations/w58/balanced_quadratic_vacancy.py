"""Exhaustively verify the two-block quadratic construction on small cubes."""
from collections import Counter
from itertools import combinations
from math import comb


def quadratic_row(x, axis, a, n):
    left = (1 << a) - 1
    right = (1 << n) - 1 - left
    if axis < a:
        return ((x & left & ~(1 << axis)).bit_count() % 2) == 0
    count = (x & left).bit_count()
    low = (count + comb(count, 2)) % 2
    return ((x & right & ~(1 << axis)).bit_count() % 2) == low


def degree(table):
    coef = [int(t) for t in table]
    step = 1
    while step < len(coef):
        for pos in range(len(coef)):
            if pos & step:
                coef[pos] ^= coef[pos ^ step]
        step *= 2
    return max((p.bit_count() for p, value in enumerate(coef) if value), default=0)


def check(a, b):
    n = a + b
    rows = [[quadratic_row(x, i, a, n) for x in range(1 << n)] for i in range(n)]
    for i, row in enumerate(rows):
        assert all(t == row[x ^ (1 << i)] for x, t in enumerate(row))
        assert sum(row) == 1 << (n-1)
        assert degree(row) == (1 if i < a else 2)
    same, cross = Counter(), Counter()
    for i, j in combinations(range(n), 2):
        counts = cross if i < a <= j else same
        for x in range(1 << n):
            if x & ((1 << i) | (1 << j)):
                continue
            counts[sum((rows[i][x], rows[i][x ^ (1 << j)],
                        rows[j][x], rows[j][x ^ (1 << i)]))] += 1
    factor = a * b * (1 << (n-4))
    assert cross == {0: factor, 2: factor, 3: 2 * factor}
    assert same == {2: (comb(a,2) + comb(b,2)) * (1 << (n-2))}
    return sum(cross.values()) + sum(same.values()), cross[0]


if __name__ == "__main__":
    total_faces = total_empty = examples = 0
    for n in range(4, 11):
        for a in range(2,n-1):
            faces, empty = check(a,n-a)
            examples += 1
            total_faces += faces
            total_empty += empty
            if 2*a == n:
                print("equal blocks", a, a, "faces", faces, "empty", empty)
    print("examples", examples, "inspected faces", total_faces, "empty faces", total_empty)
