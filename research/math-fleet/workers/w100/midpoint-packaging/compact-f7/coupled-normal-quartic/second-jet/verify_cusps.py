"""Recheck the cusp family minors using the actual vector quartic contractions."""
import importlib.util
import json
from itertools import product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
SPEC = importlib.util.spec_from_file_location("quartic", ROOT / "second-jet" / "verify_xyz.py")
QUARTIC = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(QUARTIC)


def trim(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def add(left, right):
    result = [0] * max(len(left), len(right))
    for i, value in enumerate(left):
        result[i] += value
    for i, value in enumerate(right):
        result[i] += value
    return trim(result)


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, first in enumerate(left):
        for j, second in enumerate(right):
            result[i + j] += first * second
    return trim(result)


def divide_exact(numerator, denominator):
    remainder = trim(numerator[:])
    result = [0] * (max(0, len(remainder) - len(denominator)) + 1)
    while any(remainder) and len(remainder) >= len(denominator):
        degree = len(remainder) - len(denominator)
        coefficient, residue = divmod(remainder[-1], denominator[-1])
        assert residue == 0
        result[degree] = coefficient
        for i, value in enumerate(denominator):
            remainder[degree + i] -= coefficient * value
        trim(remainder)
    assert not any(remainder)
    return trim(result)


def primitive(poly):
    poly = trim(poly[:])
    divisor = gcd(*poly)
    if divisor == 0:
        return [0]
    if poly[-1] < 0:
        divisor = -divisor
    return [value // divisor for value in poly]


def polynomial_gcd(left, right):
    left, right = primitive(left), primitive(right)
    while any(right):
        remainder = left[:]
        while any(remainder) and len(remainder) >= len(right):
            degree = len(remainder) - len(right)
            lead = remainder[-1]
            remainder = [value * right[-1] for value in remainder]
            for i, value in enumerate(right):
                remainder[degree + i] -= lead * value
            remainder = primitive(remainder)
        left, right = right, remainder
    return primitive(left)


def determinant(matrix):
    matrix = [[trim(entry[:]) for entry in row] for row in matrix]
    previous, sign = [1], 1
    for column in range(len(matrix) - 1):
        pivot = next((i for i in range(column, len(matrix)) if any(matrix[i][column])), None)
        if pivot is None:
            return [0]
        if pivot != column:
            matrix[pivot], matrix[column] = matrix[column], matrix[pivot]
            sign = -sign
        diagonal = matrix[column][column]
        for i in range(column + 1, len(matrix)):
            for j in range(column + 1, len(matrix)):
                numerator = add(multiply(diagonal, matrix[i][j]),
                                [-value for value in multiply(matrix[i][column], matrix[column][j])])
                matrix[i][j] = divide_exact(numerator, previous)
        for i in range(column + 1, len(matrix)):
            matrix[i][column] = [0]
        previous = diagonal
    return [sign * value for value in matrix[-1][-1]]


def main():
    certificate = json.loads(Path(__file__).with_name("cusp-family.json").read_text())
    kernel = certificate["kernel"]
    grid = list(product(range(-2, 3), repeat=3))
    for cubic in ({(0, 0, 2): 1}, {(1, 1, 1): 1}):
        assert all(QUARTIC.dot(row, kernel) == 0
                   for point in grid for row in QUARTIC.rows(cubic, point))
    determinants = []
    for minor in [certificate["initial"], *certificate["other_minors"]]:
        matrix = []
        for point, output in minor["rows"]:
            constant = QUARTIC.rows({(0, 0, 2): 1}, point)[output]
            linear = QUARTIC.rows({(1, 1, 1): 1}, point)[output]
            matrix.append([[constant[i], linear[i]] for i in range(29)])
        actual = determinant(matrix)
        assert actual == [int(value) for value in minor["det"]]
        determinants.append(actual)
    for sample, output in certificate["initial"]["rows"]:
        mirrored = [sample[0], -sample[1], sample[2]]
        row_sign = -1 if output == 1 else 1
        for cubic, parameter_sign in [({(0, 0, 2): 1}, 1), ({(1, 1, 1): 1}, -1)]:
            original = QUARTIC.rows(cubic, sample)[output]
            reflected = QUARTIC.rows(cubic, mirrored)[output]
            for index, (value, transformed) in enumerate(zip(original, reflected)):
                column_sign = (-1)**QUARTIC.BASIS[index].count(1)
                assert parameter_sign * value == row_sign * column_sign * transformed
    common = polynomial_gcd(determinants[0], [(-1)**i * value
                                              for i, value in enumerate(determinants[0])])
    for poly in determinants[1:]:
        common = polynomial_gcd(common, poly)
    assert common == [0, 0, 0, 1]
    point = (0, 0, 1)
    assert not any(QUARTIC.rows({(0, 0, 2): 1}, point)[2])
    assert not any(QUARTIC.rows({(1, 1, 1): 1}, point)[2])
    prolonged = QUARTIC.rows(QUARTIC.cubic_slice(kernel, 2), point)[2]
    assert QUARTIC.dot(prolonged, kernel) == 12
    cylinder = {(0, 0, 0): 1, (1, 1, 1): 1}
    rows = [row for point in grid for row in QUARTIC.rows(cylinder, point)]
    pure = [0] * 30
    pure[-1] = 1
    assert QUARTIC.modular_rank(rows) == 29
    assert all(QUARTIC.dot(row, pure) == 0 for row in rows)
    assert not any(any(row) for row in QUARTIC.rows(cylinder, point))
    assert QUARTIC.dot(QUARTIC.rows(QUARTIC.cubic_slice(pure, 2), point)[2], pure) == 3
    print("Cusp family: exact polynomial gcd b^3, kernel rank 29, prolonged coordinate 12")
    print("Two equal active coordinate weights: kernel rank 29, prolonged coordinate 3")


if __name__ == "__main__":
    main()
