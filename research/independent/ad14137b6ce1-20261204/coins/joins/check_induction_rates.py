"""Exact rational certificates for the uniform signed-code entropy inequalities."""

from fractions import Fraction as F


def log_upper(x, y):
    return x**y.denominator < 2**y.numerator


r = F(3567, 1000)
assert log_upper(F(237, 20), r)
# Cross entropy against Bernoulli parameter .14 bounds all binary entropies.
intercept = F(2176, 10000)
slope = F(2619, 1000)
assert log_upper(F(50, 43), intercept)
assert log_upper(F(43, 7), slope)
for a in (F(7, 64), F(1, 6)):
    assert 1 + 12 * a - (1 + r) * (intercept + slope * a) > F(1, 100)
assert F(1, 100) - (r - 1) / 1000 > F(7, 1000)
# Endpoints for dense branch and upper-bit headroom.
assert log_upper(F(6**6, 5**5), F(3901, 1000))
assert log_upper(F(3**3, 2**2), F(2755, 1000))
assert F(3901, 6000) + F(1, 1000) + F(1, 3) < F(99, 100)
assert F(3901, 1000) + F(6, 1000) < F(512, 130)
assert F(2755, 3000) + F(1, 1000) < F(92, 100)
print('All strict rational pressure, entropy, dimension, and overlap bounds passed.')
