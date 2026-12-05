"""Check the Ramsey book identities on small graphs and the Paley graph of order 17."""

from collections import Counter
from itertools import combinations
from math import comb
import json


def check(rows):
    n = len(rows)
    whole = (1 << n) - 1
    blue = [whole ^ (neighbors | (1 << v)) for v, neighbors in enumerate(rows)]
    pairs = list(combinations(range(n), 2))
    books = []
    for u, v in pairs:
        color = rows if rows[u] & (1 << v) else blue
        books.append((color[u] & color[v]).bit_count())
    b = 1 + max(books)
    order_gap = 4 * b + 1 - n
    degree_error = sum((r.bit_count() - t.bit_count()) ** 2 for r, t in zip(rows, blue))
    ordered_book_deficit = 2 * sum(b - 1 - value for value in books)
    assert 4 * ordered_book_deficit + 3 * degree_error == n * (n - 1) * order_gap
    assert order_gap >= 0
    if order_gap == 1:
        unsaturated = 2 * sum(value < b - 1 for value in books)
        assert 4 * unsaturated <= n * (n - 4)
    if order_gap == 0:
        assert all(row.bit_count() == 2 * b for row in rows)
        for u, v in pairs:
            expected = b - 1 if rows[u] & (1 << v) else b
            assert (rows[u] & rows[v]).bit_count() == expected
    return b, order_gap


def exhaust(n):
    pairs = list(combinations(range(n), 2))
    rows = [0] * n
    gaps = Counter()
    # A binary reflected Gray code changes one undirected edge per coloring.
    for i in range(1 << len(pairs)):
        if i:
            u, v = pairs[(i & -i).bit_length() - 1]
            rows[u] ^= 1 << v
            rows[v] ^= 1 << u
        _, gap = check(rows)
        gaps[gap] += 1
    assert sum(gaps.values()) == 2 ** comb(n, 2)
    return dict(order=n, labeled_colorings=sum(gaps.values()), equality=gaps[0], one_below=gaps[1])


def paley17():
    residues = {v * v % 17 for v in range(1, 17)}
    rows = [sum(1 << v for v in range(17) if (v - u) % 17 in residues) for u in range(17)]
    b, gap = check(rows)
    assert (b, gap) == (4, 0)
    return dict(order=17, B=b, gap=gap, degree=8, adjacent_common=3, nonadjacent_common=4)


if __name__ == '__main__':
    print(json.dumps({'small_graphs': [exhaust(n) for n in range(2, 7)], 'paley': paley17()}, indent=2))
