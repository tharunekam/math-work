"""Exact coefficients through z^3, for z = 1/N and lambda = (1)."""

from fractions import Fraction
from math import prod


SHAPES = [(1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1)]
DEGREE = 3


def shape_data(shape):
    cells = [(i, j) for i, width in enumerate(shape) for j in range(width)]
    contents = [j - i for i, j in cells]
    hook_lengths = [
        shape[i] - j + sum(width > j for width in shape[i + 1 :])
        for i, j in cells
    ]
    return contents, prod(hook_lengths), prod(c for c in contents if c)


def term(shape, normalization):
    contents, hooks, t = shape_data(shape)
    # Character of a single full-length cycle, by Murnaghan–Nakayama.
    character = (-1) ** (len(shape) - 1) if all(w == 1 for w in shape[1:]) else 0
    weight = Fraction(character * t**2)
    weight = weight * hooks if normalization == "Schur" else weight / hooks
    coefficients = [Fraction(0) for _ in range(DEGREE + 1)]
    coefficients[len(contents)] = weight
    for c in contents:
        # Solve (1 + c*z)*new = old to the requested order.
        for k in range(1, DEGREE + 1):
            coefficients[k] -= c * coefficients[k - 1]
    return coefficients[1:]


def main():
    for normalization in ("Schur", "H times content polynomial"):
        totals = [Fraction(0) for _ in range(DEGREE)]
        print(normalization)
        print("shape | [z] | [z^2] | [z^3]")
        for shape in SHAPES:
            coefficients = term(shape, normalization)
            totals = [a + b for a, b in zip(totals, coefficients)]
            print(shape, *coefficients, sep=" | ")
        print("LHS", *totals, sep=" | ")
        print("RHS", 1, 0, 0, sep=" | ")
        print()
        expected = [1, 0, 41] if normalization == "Schur" else [1, 0, 0]
        assert totals == expected


if __name__ == "__main__":
    main()
