"""Check exact normalized deletion ceilings and the finite-support comparison."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json

ceiling = 312
previous = None
rows = {}
orders = [16, 17, 18, 19, 26, 177, 256, 1024, 4096, 65536]
for order in range(16, 65537):
    if order > 16:
        ceiling = order * ceiling // (order - 3)
    upper = Fraction(ceiling, comb(order, 3))
    lower = upper - Fraction(3, order * (order - 1))
    if previous is not None:
        assert previous[0] < lower <= upper <= previous[1]
    previous = (lower, upper)
    if order in orders:
        rows[order] = {"count": ceiling, "lower": str(lower), "upper": str(upper)}
assert Fraction(rows[256]["lower"]) > Fraction(5493, 10000)
assert Fraction(rows[256]["upper"]) < Fraction(55, 100)
for support in range(1, 10001):
    size = 100 * support
    margin = Fraction(1479, 10000) / size - (Fraction(16, 10) + 6 * support) / size**2
    assert margin >= Fraction(1, 1400 * support)
actual = {"base": 16, "ceiling": 312, "rows": rows, "adjacent_checks": 65520, "support_checks": 10000}
expected = json.loads(Path(__file__).with_name("endpoints.json").read_text())
assert json.loads(json.dumps(actual)) == expected
print(json.dumps({"exit_status": 0, "adjacent_checks": 65520, "support_checks": 10000}))
