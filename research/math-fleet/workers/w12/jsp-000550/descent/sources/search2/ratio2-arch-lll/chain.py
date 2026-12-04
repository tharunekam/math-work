"""Check the two genuine period inputs, lattice receipts, and handoff bounds."""
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
PERIODS = HERE.parent.parent / "c/ratio2-real-periods"
def read_json(path):
    return json.loads(path.read_text())

def intervals(periods):
    return [b for row in periods["two_point_logs_rows"] + periods["real_period_columns"] for b in row]

small = read_json(PERIODS / "periods512.json")
large = read_json(PERIODS / "periods8500.json")
scale = 10 ** (large["denominator_power_of_ten"] - small["denominator_power_of_ten"])
pairs = list(zip(intervals(small), intervals(large), strict=True))
assert len(pairs) == 14
for (a, b), (c, d) in pairs:
    assert int(a) * scale <= int(c) <= int(d) <= int(b) * scale
for name, digits, bits, bound, expected in [
    ("large", 8500, 28000, 2020, 3206),
    ("small", 512, 384, 25, 47),
]:
    out = subprocess.check_output([
        sys.executable, str(HERE / "lattice.py"), str(PERIODS / f"periods{digits}.json"),
        "--bits", str(bits), "--coefficient-digits", str(bound),
        "--transform", str(HERE / f"{name}_transform.json"),
    ])
    assert out == (HERE / f"{name}.json").read_bytes()
    assert json.loads(out)["strict_center_upper_power10"] == expected
# log(10)<7/3 since exp(7/3)>10 already by the first seven Taylor terms.
# log(600)<7 follows e>5/2 and (5/2)^7>600.
from math import factorial
assert sum(Fraction(7, 3) ** i / factorial(i) for i in range(7)) > 10
assert Fraction(5, 2) ** 7 > 600
assert 20 * (3 * 3206 * Fraction(7, 3) + 7 + 7) < 700 ** 2
assert Fraction(7, 5) * (2 * 700 + 1) + Fraction(28, 100**2) < 2000
print(json.dumps({"interval_inclusions":len(pairs), "initial_coefficient_power10":2020,
                  "first_strict_center_power10":3206, "mw_euclidean_norm_lt":700,
                  "two_period_coefficients_absolute_lt":2000, "second_stage_input_power10":25,
                  "final_strict_center_power10":47}, indent=2))
