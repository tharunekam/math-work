"""Exact scalar verification for the two independent exterior selectors of region 301."""
from fractions import Fraction as F
import json
eps=F(1,200000);upper=F(1,50)-eps
r0=F(12507,100000);low=F(1,10);delta=eps/low**2
s0=1-low/r0;v0=2*s0**2;eta=F(1,32);tau=F(1,50)
def f(s):return 1-7*s+11*s*s-18*s**4
assert (12*r0-1)*(8*r0-1)/50>eps and 192*r0-20>0
assert s0<F(201,1000) and 22*s0<7 and F(9,2)*v0<1
reciprocal=2/(1-eta)+1/(2*eta)
assert f(s0)>delta*(1+reciprocal)
small=eta+delta/(1-eta)
cutoff=F(127,1000)
assert small<2*cutoff**2
lower_two_z=2-7*cutoff-small
assert lower_two_z>1+2*delta/tau
# Deficits at the other two indices are at most tau.
a=1-2*tau-delta/(1-tau)
b=F(1,25)-eps
assert a>0 and a*r0**2<b and upper-tau*r0>0
independent=a*r0+b/r0-tau
assert independent>F(2,5)
def put(r):return str(r)
print(json.dumps(dict(regional_uniform_upper=put(upper),gap=put(eps),cutoff_R=put(r0),
    wagner_margin_at_cutoff=put((12*r0-1)*(8*r0-1)/50),
    inner_selector_polynomial_min=put(f(s0)),
    normalized_interior_error_max=put(delta*(1+reciprocal)),
    two_remaining_z_lower=put(lower_two_z),
    two_remaining_z_upper_without_small_group=put(1+2*delta/tau),
    independent_weight_lower=put(independent)),indent=2))
