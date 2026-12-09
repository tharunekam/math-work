"""Certify the four strict logarithmic thresholds using only rational arithmetic."""
from fractions import Fraction as F
from math import factorial
import json
import sys

rows = json.load(open(sys.argv[1], encoding='utf-8'))
lower, upper = F(4812, 10000), F(48122, 100000)
lo_phi, hi_phi = F(161803, 100000), F(161804, 100000)
assert (2*lo_phi - 1)**2 < 5 < (2*hi_phi - 1)**2
assert sum(lower**i/factorial(i) for i in range(9)) + 2*lower**9/factorial(9) < lo_phi
assert hi_phi < sum(upper**i/factorial(i) for i in range(8))
for row, target, large in zip(rows, [F(357,100), F(363,100), F(80,100), F(88,100)], [True,True,False,False], strict=True):
    coefficient = F(int(row['numerator']), int(row['denominator']))
    if large:
        assert coefficient > target*upper**2
    else:
        assert coefficient < target*lower**2
print('All four strict arithmetic comparisons hold.')
