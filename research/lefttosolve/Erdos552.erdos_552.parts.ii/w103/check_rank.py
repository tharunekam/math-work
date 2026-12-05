"""Exact arithmetic checks for the Frobenius identity and rank bounds."""
from fractions import Fraction
from itertools import combinations
import json
from math import gcd


def rank(matrix):
    rows = [row.copy() for row in matrix]
    pivot_row = 0
    for col in range(len(matrix)):
        pivot = next((i for i in range(pivot_row, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[pivot_row] = rows[pivot_row], rows[pivot]
        for i in range(pivot_row + 1, len(rows)):
            if rows[i][col] == 0:
                continue
            a, b = rows[pivot_row][col], rows[i][col]
            g = gcd(a, b)
            rows[i] = [(a // g) * x - (b // g) * y
                       for x, y in zip(rows[i], rows[pivot_row])]
        pivot_row += 1
    return pivot_row


def verify(neighbors):
    n = len(neighbors)
    degrees = [row.bit_count() for row in neighbors]
    common = [[(a & b).bit_count() for b in neighbors] for a in neighbors]
    if any(common[i][j] > 1 for i, j in combinations(range(n), 2)):
        return None
    m = Fraction(sum(degrees), n)
    # Off-diagonal squared residuals do not depend on the baseline.
    off_diagonal = sum((common[i][j] - 1) ** 2
                       for i in range(n) for j in range(n) if i != j)
    for a in (0, Fraction(3, 2), min(degrees), m):
        residual = sum((common[i][i] - a) ** 2 for i in range(n)) + off_diagonal
        assert residual == n * (a*a + n - 1 - (2*a - 1)*m)
    if m > 1:
        adjacency = [[(row >> j) & 1 for j in range(n)] for row in neighbors]
        nullity = n - rank(adjacency)
        assert nullity * (m - 1)**2 <= n * (n - 1 - m*(m - 1))
    return m


def labeled_graphs(n):
    edges = list(combinations(range(n), 2))
    neighbors = [0] * n
    yield neighbors
    # Consecutive Gray codes differ in the bit indexed by v_2(i).
    for i in range(1, 1 << len(edges)):
        bit = (i & -i).bit_length() - 1
        a, b = edges[bit]
        neighbors[a] ^= 1 << b
        neighbors[b] ^= 1 << a
        yield neighbors


def binary_field_graph(q, modulus):
    def product(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return result

    points = [(a, b) for a in range(q) for b in range(q) if a or b]
    neighbors = []
    for x, y in points:
        row = 0
        for j, (u, v) in enumerate(points):
            if product(x, v) ^ product(y, u) == 1:
                row |= 1 << j
        neighbors.append(row)
    return neighbors


def main():
    total = 0
    c4free = 0
    rank_checks = 0
    for n in range(1, 7):
        for graph in labeled_graphs(n):
            total += 1
            m = verify(graph)
            if m is not None:
                c4free += 1
                rank_checks += m > 1
    for q, modulus in ((4, 0b111), (8, 0b1011)):
        assert verify(binary_field_graph(q, modulus)) == q
    for q in range(3, 10001):
        n = q*q - 1
        bound = Fraction(n * (n - 1 - q*(q - 1)), (q - 1)**2)
        assert bound == q - Fraction(2, q - 1)
        assert bound <= q and int(bound) <= q - 1
    print(json.dumps(dict(labeled_graphs=total, c4free_graphs=c4free,
                          labeled_graph_rank_checks=rank_checks,
                          additional_binary_field_controls=[4, 8],
                          q_square_minus_one_checks=9998), indent=2))


if __name__ == "__main__":
    main()
