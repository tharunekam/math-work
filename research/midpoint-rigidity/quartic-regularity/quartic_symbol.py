"""Certify the real quartic obstruction at every orthogonally diagonal cubic.

Run 'python quartic_symbol.py' to print a deterministic JSON certificate.
The integer minor computation uses the fraction-free Bareiss determinant.
"""
import itertools
import json
from fractions import Fraction

def coefficient_matrix(size, active):
    labels = range(size)
    support = set(labels)
    columns = [
        (a, triple) for a in labels
        for triple in itertools.combinations_with_replacement(labels, 3)
        if {a, *triple} == support
    ]
    rows = [
        (r, monomial) for r in labels
        for monomial in itertools.combinations_with_replacement(labels, 4)
        if {r, *monomial} == support
    ]
    row_index = {row: index for index, row in enumerate(rows)}
    matrix = [[0] * len(columns) for _ in rows]
    for j, (a, triple) in enumerate(columns):
        for b, c, r in sorted(set(itertools.permutations(triple))):
            contributions = [
                ((a, b, c, r), 2 * (r < active)),
                ((a, a, b, c), 5 * (a < active)),
                ((a, b, c, c), -4 * (c < active)),
            ]
            for monomial, weight in contributions:
                matrix[row_index[r, tuple(sorted(monomial))]][j] += weight
    return rows, columns, matrix

def independent_rows(matrix):
    pivots = {}
    indices = []
    for index, original in enumerate(matrix):
        row = list(map(Fraction, original))
        for j in sorted(pivots):
            coefficient = row[j]
            row = [x - coefficient*y for x, y in zip(row, pivots[j])]
        if any(row):
            j = next(i for i, x in enumerate(row) if x)
            pivots[j] = [x/row[j] for x in row]
            indices.append(index)
    return indices

def determinant(matrix):
    array = [r.copy() for r in matrix]
    sign = prior = 1
    for k in range(len(array)-1):
        if not array[k][k]:
            j = next((j for j in range(k+1, len(array)) if array[j][k]), None)
            if j is None:
                return 0
            array[k], array[j] = array[j], array[k]
            sign = -sign
        pivot = array[k][k]
        for i in range(k+1, len(array)):
            for j in range(k+1, len(array)):
                numerator = pivot*array[i][j] - array[i][k]*array[k][j]
                assert numerator % prior == 0
                array[i][j] = numerator // prior
        prior = pivot
    return sign*array[-1][-1]

def certificate():
    records = []
    for size in range(1, 5):
        _, _, zero = coefficient_matrix(size, 0)
        assert all(not any(row) for row in zero)
        for active in range(1, size+1):
            rows, columns, matrix = coefficient_matrix(size, active)
            chosen = independent_rows(matrix)
            assert len(chosen) == len(columns)
            minor = [matrix[i] for i in chosen]
            det = determinant(minor)
            assert det
            records.append(dict(
                support_size=size, active_labels=active,
                column_order=columns, ambient_row_count=len(rows),
                selected_rows=[rows[i] for i in chosen],
                selected_integer_matrix=minor, determinant=det
            ))
    return records

if __name__ == '__main__':
    print(json.dumps(certificate(), indent=2))
