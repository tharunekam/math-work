"""Outward-free integer verification of the elementary numerical endpoint.
The input inequalities from the analytic/arithmetic certificates are specified
in NUMERIC_ENDPOINT.md. All inequalities involving exp here use lower Taylor
sums with positive terms, at exact rational arguments.
"""
from fractions import Fraction as F
from math import factorial, comb
from pathlib import Path
import json
def exp_lower(t, n=64):
    return sum(t**j/factorial(j) for j in range(n+1))
assert exp_lower(F(11,2))>234 and exp_lower(F(7,5))>4
assert exp_lower(F(5,2))>12 and exp_lower(F(3))>16
assert F(6,4)*F(11,2)+F(7,5)<10
assert 2*(10+6*16*3*F(5,2))<1500
assert exp_lower(F(7))>600 and exp_lower(F(11))>7*64**2
assert exp_lower(F(7))>400
assert 20*(7+7)<17**2 and 60<17**2
assert F(14,5)*17+F(7,5)+1<64
assert 5*(1500+1)+1<10000
assert exp_lower(F(4))>42
assert 16*F(9,5)<42
# K rounds upwards: sqrt(a) <=100 and log a_i=42.
K=160**1664*100*(1+5*10000*42)**7
assert K < 10**3720
# log b <= 5(1512+log(1+X)), hence absorb a+constant in 18000.
assert 5*1512+10000<18000
# The choice B=5*10^3720 in log(1+X)<=log B+(1+X)/B-1
# gives X<=7+18000*10^3720+B*log B+1, since B>=1.
assert exp_lower(F(5,2))>10 and exp_lower(F(2))>5
assert 2+3720*F(5,2)<9400
assert 7+18000*10**3720+5*10**3720*9400+1<10**3725
# all 7 coefficient abs values <=64 sqrt(1+X).
assert 64**2*(1+10**3725)<10**3732
print(json.dumps(dict(root_scale=9,absolute_scaled_root_lt=117,theta_height_lt=10,
 stable_faltings_height_abs_lt=1500,gram_lambda_gt="1/20",point_log_norm2_lt=16,
 max_graph_row_entry_bound="64 sqrt(1+X)",log_a_i=42,a_parameter_lt=10000,
 multiplier_decimal_digits=len(str(K)),log_x_lt="10^3725",
 all_seven_integer_row_entries_abs_lt="10^1866",
 disjoint_required_for_upper_bound=False,unrestricted_exclusion_from_this_check=False),indent=2))
