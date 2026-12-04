"""Exact rational evaluation of the coefficient 3/2 Gaudron parameters."""
import json
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import sys
sys.set_int_max_str_digits(0)
def exp_lower(t):
    t = F(t)
    return sum(t**j / factorial(j) for j in range(65))

# Exact branch and theta bounds, and the stable Faltings comparison.
assert 1 + F(300, 36) < 10
assert 2 * 36 * 10 == 720
assert exp_lower(7) > 720 and exp_lower(F(7, 5)) > 4
assert F(12,8) * 7 + F(7,5) < 12
assert exp_lower(3) > 16 and exp_lower(3) > 14
assert 2 * (12 + 96 * 3 * 3) < 2000

# Certified fixed local period geometry. Read the producer's stated net bounds.
from pathlib import Path
source = Path(__file__).resolve().parents[2] / "c/ratio32-real-periods/bounds.json"
b = json.loads(source.read_text())
assert F(b["period_and_chosen_log_entry_abs_lt"]) <= F(9, 10)
assert b["inverse_period_matrix_max_row_sum_lt"] <= 2
assert b["canonical_metric_eigenvalues_strictly_between"][1] <= 18
assert b["largest_squared_2theta_norm_of_eight_logs_lt"] <= 18

# Height matrix, integral point and period row.
assert exp_lower(8) > 1200
assert 50 * (8 + 9) < 30**2 and 50 * 3 < 30**2
assert (F(9,4))**2 > 5
assert 2 * (F(6,100**2) + F(9,10)*(1+F(9,4)*30)) < 128
assert 18 * (4**2 + 6**2) < 32**2
assert exp_lower(12) > 8 * 128**2
assert 2000 + 1 + 12 < 2020
# Absolute base degree five and all eight factors of dimension two.
assert F(18*9, 5) < 40 and 26 < 40
assert exp_lower(4)>40 and 5*(2000+1)+1 < 11000
assert 11000 < 105**2
assert 13*(16+2)**2//2 == 2106
K = 180**2106 * 105 * (1 + 5 * 11000 * 40)**8
assert K < 10**4803
assert 5 * 2020 + 11000 < 22000
assert exp_lower(F(5,2)) > 10 and exp_lower(2) > 5 and exp_lower(4) > 32
assert 4803*F(5,2)+2 < 12020
assert 4 + 22000*10**4803 + 5*10**4803*12020 + 1 < 10**4808
assert 128**2 * (1+10**4808) < 10**(2*2407)
# Exact coefficients enter the next lattice if the high-stage lower bound passes.
Q=1<<48000
assert 6*Q < 10**(2500+2*5980)
assert 50*(3*5980*F(5,2)+8+9) < 1500**2
assert 2*(F(6, 100**2)+F(9,10)*(1+F(9,4)*1500)) < 10000
print(json.dumps({"absolute_scaled_root_bound":360,"branch_difference_bound":720,
  "theta_height_lt":12,"stable_Faltings_height_abs_lt":2000,"degree":5,
  "abelian_product_dimension":16,"quotient_codimension":2,"h_zero":True,
  "row_linf_bound":"128 sqrt(1+log x)", "log_ai":40,"a_lt":11000,
  "Gaudron_multiplier_decimal_digits":len(str(K)),
  "log_x_lt_power10":4808, "global_row_absolute_lt_power10":2407,
  "large_lattice_requested_coefficient_bound_power10":2500,
  "conditional_on_large_minimum": {"center_lt_power10":5980,
     "basis_coeff_euclidean_norm_lt":1500,"all_coeff_abs_lt":10000}},indent=2))
