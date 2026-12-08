"""Check the local orders and explicit height constants for two fixed degrees.

Run from the paper directory with Python 3 and SymPy:
    python3 runge_height_controls.py
"""

from fractions import Fraction
from math import gcd, lcm
import json

from sympy import Matrix

from runge_columns import EVEN, series, signature


def verify(differences, degree):
    real_order = degree - 5
    radius_inverse = 2 * max(1, *map(abs, differences))
    column_bound = radius_inverse // 2
    weights = {mask: mask.bit_count() // 2 for mask in EVEN}
    radicands = {
        mask: [value for i, value in enumerate(differences) if mask & (1 << i)]
        for mask in EVEN
    }
    inverse = {
        mask: series(values, Fraction(-1, 2), degree)
        for mask, values in radicands.items()
    }
    direct = {
        mask: series(values, Fraction(1, 2), 2 * degree)
        for mask, values in radicands.items()
    }

    def polynomial_entry(mask, power, monomial):
        index = monomial - weights[mask] - power
        return inverse[mask][index] if index >= 0 else 0

    def real_coefficient(pole_pattern, monomial, order):
        return sum(
            signature(mask, pole_pattern)
            * sum(
                polynomial_entry(mask, power, monomial)
                * direct[mask][power + weights[mask] + order]
                for power in range(degree - weights[mask] + 1)
            )
            for mask in EVEN
        )

    quartic_constraints = [
        [inverse[mask][j - 1] for j in range(1, degree + 1)]
        for mask in EVEN if weights[mask] == 2
    ]
    orders, ranks, bounds = [], [], []
    for pole in range(1, 16):
        constraints = Matrix(
            quartic_constraints
            + [
                [real_coefficient(pole, j, order) for j in range(1, degree + 1)]
                for order in range(1, real_order)
            ]
        )
        vector = [Fraction(value) for value in constraints.nullspace()[0]]
        ranks.append(constraints.rank())
        rational = {
            mask: [
                sum(vector[j - 1] * polynomial_entry(mask, power, j)
                    for j in range(1, degree + 1))
                for power in range(degree - weights[mask] + 1)
            ]
            for mask in EVEN
        }
        denominator = lcm(*(v.denominator for row in rational.values() for v in row))
        divisor = gcd(*(int(v * denominator) for row in rational.values() for v in row))
        coefficients = {
            mask: [int(v * denominator) // divisor for v in row]
            for mask, row in rational.items()
        }
        bounds.append(sum(
            abs(v) * radius_inverse**power * (3 * column_bound)**weights[mask]
            for mask, row in coefficients.items() for power, v in enumerate(row)
        ))

        expansions = {
            mask: {
                order: sum(
                    value * direct[mask][power + weights[mask] + order]
                    for power, value in enumerate(row)
                    if 0 <= power + weights[mask] + order <= 2 * degree
                )
                for order in range(-degree, degree + 1)
            }
            for mask, row in coefficients.items()
        }

        def coefficient(branch, order):
            return sum(
                signature(mask, pole ^ branch) * expansions[mask][order]
                for mask in EVEN
            )

        for branch in range(16):
            has_pole = any(coefficient(branch, j) for j in range(-degree, 0))
            assert has_pole == (branch == pole)
        first = next(j for j in range(1, degree + 1) if coefficient(0, j))
        assert real_order <= first <= degree
        for j in range(degree + 1):
            assert (coefficient(0, j) * 2**(2 * (degree + j))).denominator == 1
        assert abs(coefficient(0, first)) >= Fraction(1, 2**(4 * degree))
        orders.append(first)

    bound = max(bounds)
    order_sum = sum(orders)
    return {
        "differences": differences,
        "D": degree,
        "m": real_order,
        "rank_range": [min(ranks), max(ranks)],
        "real_orders_by_pole_pattern_1_through_15": orders,
        "order_sum": order_sum,
        "refined_exponent": str(Fraction(2 * degree, order_sum)),
        "B": bound,
        "K": radius_inverse * (1 + 2**(4 * degree) * bound * radius_inverse**degree),
    }


if __name__ == "__main__":
    print(json.dumps([verify([0, 1, 2, 3, 4], degree) for degree in (6, 9)], indent=2))
