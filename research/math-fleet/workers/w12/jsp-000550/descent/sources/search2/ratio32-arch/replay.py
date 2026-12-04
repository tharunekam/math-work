"""Recompute the Gaudron constants and both exact lattice certificates."""
import json
from pathlib import Path
import subprocess
import sys
sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
PERIOD = HERE.parents[1] / "c/ratio32-real-periods"
cases = [("small", 512, 80, 4, 11), ("large", 18000, 48000, 2500, 5976)]
def run(args, ref):
    out = subprocess.check_output([sys.executable, *args], cwd=HERE)
    assert out == (HERE / ref).read_bytes()
    return json.loads(out)
cutoff = run(["cutoff.py"], "cutoff.json")
assert cutoff["global_row_absolute_lt_power10"] == 2407
assert cutoff["large_lattice_requested_coefficient_bound_power10"] == 2500
assert cutoff["conditional_on_large_minimum"] == {
    "center_lt_power10":5980, "basis_coeff_euclidean_norm_lt":1500, "all_coeff_abs_lt":10000}
rows = []
norms = []
for name, digits, bits, bound, expected in cases:
    p = PERIOD/f"periods{digits}.json"
    data = json.loads(p.read_text())
    assert data["denominator_power_of_ten"] == digits
    rows.append([list(map(int,b)) for v in data["two_point_logs_rows"]+data["real_period_columns"] for b in v])
    r = run(["lattice.py", str(p), "--bits", str(bits), "--bound-digits", str(bound),
             "--transform", str(HERE/f"{name}_transform.json")], f"{name}.json")
    assert r["strict_center_upper_power_ten"] == expected
    norms.append(r["norm_lower_power_two"])
factor = 10**(18000-512)
assert len(rows[0]) == len(rows[1]) == 16
for (a,b),(c,d) in zip(*rows, strict=True):
    assert a*factor <= c <= d <= b*factor
print(json.dumps({"log_x_initial_lt_power10":4808,"initial_coefficient_bound_lt_power10":2407,
  "nested_intervals":16, "large_norm_lower_bits":norms[1],"intermediate_center_lt_power10":5976,
  "small_input_coefficient_bound":10000,"small_norm_lower_bits":norms[0],"final_center_lt_power10":11},indent=2))
