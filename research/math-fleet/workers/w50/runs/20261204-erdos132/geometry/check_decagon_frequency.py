"""Exact restrictions on a frequent nonrational squared length in a decagonal frame."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import json


def root(x):
    if x<0:
        return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None


types = [(F(4),F(-1)),(F(4),F(1)),(F(20),F(-5)),(F(20),F(5)),(F(5,4),F(0))]
ratios=set()
overlaps=[]
for (H,s),(J,t) in combinations(types,2):
    if H==J or s==t:
        continue
    x=(H-J)/(s-t)
    if x<=0:
        continue
    f=x+H/x-s
    assert f==x+J/x-t
    ratios.add(f)
    overlaps.append([str(H),str(s),str(J),str(t),str(x),str(f)])
ang=set()
for f in ratios:
    for s in [-1,1]:
        b=(f+s)/2
        z=root(b*b-4)
        if z is not None and b>0:
            ang.update([t for t in ((b+z)/2,(b-z)/2) if t>=1])
assert ang=={F(4,3),F(11,8),F(2)}
assert all(a*b not in ang for a in ang for b in ang)
print(json.dumps({"overlap_columns":["product1","sum_offset1","product2","sum_offset2",
          "site_squared_radius_over_abs_irrational_coefficient","trace_over_abs_irrational_coefficient"],
          "positive_overlaps":overlaps,"frequent_trace_ratios":list(map(str,sorted(ratios))),
          "same_type_radius_ratios_at_least_one":list(map(str,sorted(ang))),
          "multiplicative_triangle_count":sum(a*b in ang for a in ang for b in ang)},indent=2))
