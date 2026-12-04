"""Exact checks for the examples in SATURATED_NEGATIVE_FIELD_INTERPOLATION.md."""
from fractions import Fraction as F
from math import factorial


def check(aspect, log_upper, contraction, error, delta):
    # Prove log(r/(r-1)) < log_upper by a lower exponential Taylor sum.
    exp_lower = sum(log_upper**k / factorial(k) for k in range(12))
    assert exp_lower > aspect / (aspect - 1)
    assert (aspect - 1) + aspect * (1 - log_upper) > 0
    assert (1 / aspect + log_upper) / 2 < contraction
    empty = 2 * (aspect - 1) / (2 * aspect - 1)
    assert 0 < error + delta < empty
    gamma = delta + (error + 2 * delta) * contraction / (1 - (error + delta) / empty)
    assert gamma < error / (1 + error)


check(F(7, 5), F(627, 500), F(197, 200), F(1, 500), F(1, 10**7))
check(F(2), F(347, 500), F(3, 5), F(1, 10), F(1, 10**4))
print("Both field-interpolation examples passed exact rational checks.")
