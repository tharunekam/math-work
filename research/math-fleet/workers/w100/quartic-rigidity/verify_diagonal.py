"""Reconstruct the quartic coefficients and verify all ten exact integer certificates."""
import json
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path


def entries(size, active):
    coordinates = range(size)
    full = set(coordinates)
    columns = [(a, *slots) for a in coordinates
               for slots in combinations_with_replacement(coordinates, 3)
               if {a, *slots} == full]
    rows = {}
    for column, (a, *slots) in enumerate(columns):
        for output, b, c in product(coordinates, repeat=3):
            if sorted((output, b, c)) != slots:
                continue
            terms = [(output, 2 * (output < active)),
                     (a, 5 * (a < active)),
                     (c, -4 * (c < active))]
            for repeat, coefficient in terms:
                row = (output, *sorted((a, b, c, repeat)))
                rows.setdefault(row, [0] * len(columns))[column] += coefficient
    return columns, rows


def determinant(matrix):
    rows = [[Fraction(value) for value in row] for row in matrix]
    result = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != j:
            rows[pivot], rows[j] = rows[j], rows[pivot]
            result *= -1
        diagonal = rows[j][j]
        result *= diagonal
        for i in range(j + 1, len(rows)):
            multiplier = rows[i][j] / diagonal
            rows[i] = [a - multiplier * b for a, b in zip(rows[i], rows[j])]
    return result


def verify(block):
    size, active = block["support"], block["nonzero"]
    columns, rows = entries(size, active)
    assert [list(c) for c in columns] == block["columns"]
    matrix = [rows[tuple(r)] for r in block["rows"]]
    assert matrix == block["matrix"]
    det = int(block["determinant"])
    assert det != 0 and det == determinant(matrix)
    adj = [[int(x) for x in row] for row in block["adjugate"]]
    n = len(columns)
    assert len(adj) == n and all(len(row) == n for row in adj)
    for i, j in product(range(n), repeat=2):
        assert sum(adj[i][k] * matrix[k][j] for k in range(n)) == det * (i == j)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("diagonal-blocks.json").read_text())
    assert [(b["support"], b["nonzero"]) for b in data] == [
        (k, s) for k in range(1, 5) for s in range(1, k + 1)]
    for block in data:
        verify(block)
    print("Verified all ten quartic minors and their integer adjugates.")
