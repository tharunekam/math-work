"""Exact small determinants and integer bounds for independent_palette.md."""

import itertools
import json
from fractions import Fraction


def determinant(rows):
    entries = [[Fraction(value) for value in row] for row in rows]
    n = len(entries)
    result = Fraction(1)
    for j in range(n):
        pivot = next((i for i in range(j, n) if entries[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            entries[j], entries[pivot] = entries[pivot], entries[j]
            result = -result
        leading = entries[j][j]
        result *= leading
        for i in range(j + 1, n):
            multiple = entries[i][j] / leading
            for k in range(j + 1, n):
                entries[i][k] -= multiple * entries[j][k]
    return result


def quadratic_row(x, y):
    return [1, x, y, x * x, x * y, y * y]


def main():
    binary_rows = [
        quadratic_row(b - a, c - a) + [a]
        for a, b, c in itertools.product(range(2), repeat=3)
    ]
    cofactors = [determinant(binary_rows[:i] + binary_rows[i + 1 :]) for i in range(8)]
    assert cofactors == [-4, -4, 4, 4, 4, 4, -4, -4]
    triangle_grid = [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1)]
    conic_check = determinant([quadratic_row(x, y) for x, y in triangle_grid])
    assert abs(conic_check) == 4
    bicliques = []
    for anchors, targets in [(43, 7), (27, 8), (15, 24)]:
        least_rank = next(r for r in range(anchors) if 2 + 2 * r * (r + 1) >= anchors)
        upper = Fraction(targets * (targets - 1), 2 ** (least_rank + 1))
        quotient, remainder = divmod(targets, 6)
        forced = 6 * quotient * (quotient - 1) // 2 + remainder * quotient
        assert upper < forced
        bicliques.append([anchors, targets, least_rank, str(upper), forced])
    print(json.dumps({
        'binary_minors': list(map(int, cofactors)),
        'conic_interpolation_determinant': int(conic_check),
        'binary_bicliques': bicliques,
        'common_neighbor_bound_independent': 6 + 9 * 12,
        'common_neighbor_bound_degree_nine': 6 + 54 * 35,
    }, indent=2))


if __name__ == '__main__':
    main()
