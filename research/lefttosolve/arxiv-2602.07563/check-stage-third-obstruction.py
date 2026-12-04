"""Compare the conditional-covariance formula with first-event series through order 3."""

from fractions import Fraction
from functools import lru_cache


def third_cumulant(size, weights):
    @lru_cache(None)
    def remaining(stage, count):
        horizon = size - stage
        if stage > size or horizon + count == 0:
            return [Fraction(1)] + [Fraction(0)] * 3
        total = horizon + count
        increment = weights[stage - 1] * Fraction(count, total)
        next_coeffs = [Fraction(0)] * 4
        if count:
            after_death = remaining(stage, count - 1)
            for order in range(4):
                next_coeffs[order] += Fraction(count, total) * after_death[order]
        if horizon:
            after_stage = remaining(stage + 1, count + 1)
            for order in range(4):
                next_coeffs[order] += Fraction(horizon, total) * after_stage[order]
        result = [Fraction(1)]
        for order in range(1, 4):
            result.append(next_coeffs[order] + increment * result[order - 1])
        return result

    _, a, b, c = remaining(1, 1)
    return 6 * c - 6 * a * b + 2 * a**3


def tilted_formula(size, weights):
    gap = Fraction(1, size**2 * (size - 1))
    tail = sum(Fraction(1, j) for j in range(1, size + 1))
    prefix = result = Fraction(0)
    for rate in range(size - 2):
        weight = weights[size - rate - 1]
        result += 2 * weight * (weight + prefix) / (rate + 1) - 2 * tail * weight**2
        prefix += weight
        tail -= Fraction(1, rate + 1)
    return gap * result


def check(size, weights):
    selected = [int(i == 2) for i in range(1, size + 1)]
    plus = [a + b for a, b in zip(weights, selected)]
    minus = [a - b for a, b in zip(weights, selected)]
    mixed = (
        third_cumulant(size, plus)
        - third_cumulant(size, minus)
        - 2 * third_cumulant(size, selected)
    ) / 6
    assert mixed == tilted_formula(size, weights)
    return mixed


for size in range(3, 19):
    square = [0, 0] + [Fraction(1, j) for j in range(3, size + 1)]
    signed = [0, 0] + [Fraction((-1) ** j * (j + 2), 3) for j in range(3, size + 1)]
    value = check(size, square)
    check(size, signed)
    if size == 12:
        assert value == Fraction(7029811909, 16869602889216000)
        print(f"12-square mixed cumulant = {value}")
print("32 independent exact identities passed")
