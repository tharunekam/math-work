"""Verify an explicit size-11 reflection basis using only the Python standard library."""

from itertools import combinations
from math import isqrt, prod

DIMENSION = 11
GENERATORS = 15
PRIME = 65521
EXPECTED_DETERMINANT = 50268


def matrix_product(left, right):
    columns = list(zip(*right))
    return [
        [sum(x * y for x, y in zip(row, col)) for col in columns]
        for row in left
    ]


def determinant_mod_prime(matrix, prime):
    entries = [[value % prime for value in row] for row in matrix]
    determinant = 1
    for column in range(len(entries)):
        pivot_row = next(
            (row for row in range(column, len(entries)) if entries[row][column]), None
        )
        if pivot_row is None:
            return 0
        if pivot_row != column:
            entries[pivot_row], entries[column] = entries[column], entries[pivot_row]
            determinant = -determinant
        pivot = entries[column][column]
        determinant = determinant * pivot % prime
        pivot_inverse = pow(pivot, -1, prime)
        for row in range(column + 1, len(entries)):
            factor = entries[row][column] * pivot_inverse % prime
            if factor:
                for j in range(column, len(entries)):
                    entries[row][j] = (entries[row][j] - factor * entries[column][j]) % prime
    return determinant


def main():
    assert all(PRIME % divisor for divisor in range(2, isqrt(PRIME) + 1))
    identity = [[int(i == j) for j in range(DIMENSION)] for i in range(DIMENSION)]
    reflections = []
    norms = []
    for a in range(1, GENERATORS + 1):
        vector = [1 + pow(a, r, 17) for r in range(1, DIMENSION + 1)]
        norm = sum(x * x for x in vector)
        assert norm % PRIME
        numerator = [
            [norm * identity[i][j] - 2 * vector[i] * vector[j] for j in range(DIMENSION)]
            for i in range(DIMENSION)
        ]
        target = [[norm**2 * value for value in row] for row in identity]
        assert matrix_product(numerator, numerator) == target
        norms.append(norm)
        reflections.append(numerator)

    basis_numerators = [identity, *reflections]
    for i, j in combinations(range(GENERATORS), 2):
        if j - i > GENERATORS // 2:
            i, j = j, i
        basis_numerators.append(matrix_product(reflections[i], reflections[j]))

    rows = [[value for row in matrix for value in row] for matrix in basis_numerators]
    assert len(rows) == DIMENSION**2 and all(len(row) == len(rows) for row in rows)
    determinant = determinant_mod_prime(rows, PRIME)
    print(f"Integer numerator determinant modulo {PRIME}: {determinant}")
    print("Squared norms:", *norms)
    assert determinant == EXPECTED_DETERMINANT != 0
    normalized = determinant * pow(prod(norms), -GENERATORS, PRIME) % PRIME
    assert normalized == 45377
    print(f"Rational reflection-basis determinant modulo {PRIME}: {normalized}")


if __name__ == "__main__":
    main()
