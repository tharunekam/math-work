"""Check the rational constants in SATURATED_NEGATIVE_ASPECT_TUBES.md."""
from fractions import Fraction as F


def check(r, a, error):
    delta = F(1, 10_000)
    amplification = F(1001, 1000)
    empty = (1 + a) * (r - 1) / (r - 1 + a * r)
    lower = empty - (1 - empty) * error
    s = amplification * a / (r * (1 - delta))
    assert 0 < error < empty / (2 - empty)
    assert 0 < delta < lower
    assert (1 + delta) / (1 - delta / lower) < amplification
    assert s < 1
    assert 1 / ((1 - delta) * (1 - s)) - 1 < error


check(F(8, 3), F(1), F(61, 100))
check(F(2), F(7, 10), F(109, 200))
print("Both exact aspect-tube certificates passed.")
