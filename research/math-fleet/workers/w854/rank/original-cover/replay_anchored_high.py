"""Recheck the integer envelope for the five authenticated prime counts."""
import json
from math import isqrt
from pathlib import Path

spec = json.loads(Path(__file__).with_name("anchored-high-45.json").read_text(encoding="utf-8"))
m = 1748116320731
n = 45 * (m + 1322164) - 20868473 - 1
d = 64
e = ((n + 1)**d - 1).bit_length()
r = isqrt(n - 1) + 1
assert n == int(spec["max_n"]) and r == spec["root"] and e == spec["e"]
theta_saving = 0
cap = e
for x, count, reported in reversed(spec["cut"]):
    next_cap = (x**d - 1).bit_length()
    assert reported == next_cap and 2**(next_cap-1) < x**d <= 2**next_cap
    theta_saving += (cap-next_cap)*count
    cap = next_cap
loss = (2*r+1)*e
assert theta_saving == int(spec["weight"]) and loss == int(spec["error"])
margin = d*n + theta_saving - loss - e*m
assert margin == int(spec["margin"]) and margin > 0
assert d*45 < e
assert 45*1322164-20868473-1 >= 45
assert spec["cut"][-1][0] < 2**45 <= n
print(json.dumps({"index":m, "weighted_margin":margin, "theta_saving":theta_saving,
                  "prime_power_and_log_error":loss, "largest_argument_minus_one":n}))
