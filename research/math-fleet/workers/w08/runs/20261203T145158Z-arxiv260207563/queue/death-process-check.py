"""Compare the holding-time recurrence to Wästlund (41) over the rationals."""
from fractions import Fraction
import json

from wastlund41 import value as original_value


def queue_value(k, m, n, t):
    previous = [Fraction(1)]
    for i in range(1, k + 1):
        h, rate = n - k + i, m - i
        if rate == 0:
            return sum(weight / (1 - t / h) ** (j + 1)
                       for j, weight in enumerate(previous))
        row = [Fraction(0)] * (i + 2)
        for j in reversed(range(i + 1)):
            incoming = rate * previous[j - 1] if j else 0
            row[j] = (incoming + (j + 1) * row[j + 1]) / (rate + j - j * t / h)
        previous = row[:-1]
    return sum(previous)


if __name__ == '__main__':
    samples = [Fraction(-7, 3), Fraction(-1), Fraction(0), Fraction(1, 3)]
    checks = 0
    boundary_checks = 0
    for k in range(1, 9):
        for m in range(k, 12):
            for n in range(k, 14):
                for t in samples:
                    actual = queue_value(k, m, n, t)
                    expected = original_value(k, m, n, t)
                    assert actual == expected, (k, m, n, t, actual, expected)
                    checks += 1
                    boundary_checks += int(m == k)
    print(json.dumps({'rational_equalities': checks, 'm_equals_k_equalities': boundary_checks,
                      'signed_arguments': [str(v) for v in samples]}, indent=2))
