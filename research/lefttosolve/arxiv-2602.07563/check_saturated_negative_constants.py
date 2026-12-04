"""Exact scalar margins in the saturated negative-tube deletion argument."""
from fractions import Fraction as F
from math import factorial
import json

def exp_bounds(x):
    n = 45
    p = sum((x**j / factorial(j) for j in range(n+1)), F(0))
    e = abs(x)**(n+1) / factorial(n+1) / (1-abs(x)/(n+2))
    return p-e, p+e

a = F(5,32)
early = a*a*exp_bounds(2*a)[1]*(4/(1-a)+4/(1-a)**2+2/(1-a)**3)
late = 2/exp_bounds(F(2))[0]
assert early < F(47,100) and late < F(28,100)
assert 1-F(1,1000)-F(43,100)**2*F(3,4) > F(85,100)
assert F(1001,1000)/F(85,100) < F(5,4)
s = F(5,4)*F(1,8)/(1-F(1,10000))
assert s < F(15627,100000)
assert (1+F(11,100000))*(1+s/(1-s))-1 < F(19,100)
Q, E = F(4,5), F(19,100)
assert 1+E/(1-E/Q) < F(5,4)
assert E**2*(1+(1+E)/(2*Q))**2 < F(43,100)**2*(1-E)**2*(1-(E/Q)**2)
print(json.dumps({"early_phase_bound_lt": "47/100", "late_phase_bound_lt": "28/100",
                  "normalizer_fraction_gt": "85/100", "tail_domination_lt": "5/4",
                  "reciprocal_error_lt": "19/100", "phase_to_attenuation_lt": "43/100",
                  "all_comparisons_exact": True}, sort_keys=True))
