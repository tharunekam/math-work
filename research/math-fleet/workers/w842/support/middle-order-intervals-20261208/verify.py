"""Check all 96 finite-order weighted occupancy bounds using rational arithmetic."""
import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path


def triangular(order):
    return order * (order - 1) // 2


def check(condition, message):
    if not condition:
        raise ValueError(message)


def check_row(row):
    k, r, numerator, denominator = row
    first_target = triangular(k - 1) + 4
    ratio = 60 if first_target >= 27591 else 40 if first_target >= 14303 else 25
    threshold = ratio * first_target - 2
    n = (1 + isqrt(8 * threshold + 1)) // 2
    if triangular(n) < threshold:
        n += 1
    check(triangular(n - 1) < threshold <= triangular(n), (k, "initial order"))
    q, size = n // 4, k + 1
    check(q >= 74 and 1 <= r <= size and numerator > 0 and denominator > 0,
          (k, "support parameters"))

    x = Fraction(numerator, denominator)
    u = (1 + x) ** 6 - 1
    v = (1 + x) ** 7 - 1
    y = Fraction(size, 4 * q - size) / u
    z6, z7 = 1 + y * u, 1 + y * v
    mass = 6 * q * x * y / z7 ** 2
    check(0 < y <= 1, (k, "occupancy weight"))
    check(size + 2 * q * (y * u) ** 2 < Fraction(18 * r * q, 6 * q + 74),
          (k, "decreasing bound"))
    # Cross-multiply the rational powers once, avoiding a large common divisor.
    factors = [(z6, 4 * (q - 74)), (z7, 296), (1 / x, 4 * r),
               (1 / y, size), (1 / mass, 2)]
    left, right = 1, 4 * comb(6 * q + 74, r) ** 3
    for factor, exponent in factors:
        left *= factor.numerator ** exponent
        right *= factor.denominator ** exponent
    check(left < right, (k, "expected dense sets"))
    old = min(triangular(k) - 1, triangular(k + 1) - 2 * (3 * k // 4) + 1)
    new = min(triangular(k) - 1, triangular(k + 1) - 2 * (r - 1) + 1)
    return new - old


def main():
    rows = json.loads(Path(__file__).with_name("orders.json").read_text())
    orders = [k for k in range(74, 362) if k % 2 and k % 3]
    check([row[0] for row in rows] == orders, "order table domain")
    gain = sum(check_row(row) for row in rows)
    check(len(rows) == 96 and gain == 5618, "coverage comparison")
    print(f"{len(rows)} orders verified; {gain} additional targets against the earlier intervals")


if __name__ == "__main__":
    main()
