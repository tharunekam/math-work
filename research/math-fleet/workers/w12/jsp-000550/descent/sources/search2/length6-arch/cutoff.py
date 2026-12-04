"""Uniform exact Gaudron parameters for the four six-term elliptic curves."""
from fractions import Fraction as F
from math import factorial
import json
def exp_lower(z):
    z=F(z)
    return sum(z**k/factorial(k) for k in range(70))
for a,b in ((1,2),(1,5),(1,10),(2,5)):
    coeff=(-8*a*b,5*a*a*b*b,a*a*b*b*(9*b*b+32*a*b+9*a*a))
    assert max(map(abs,coeff))<130000
assert 2*(1+130000)<270000
assert exp_lower(13)>270000 and exp_lower(F(7,10))>2
assert F(13,4)+F(7,10)<4
assert exp_lower(F(7,5))>4 and exp_lower(2)>6
assert 2*(4+24*F(7,5)*2)<200
# Height of variable point, positive eigenvalue, real periods.
assert 10**6*1000 < 32000**2
assert 1000*(F(8,100)+1000*(1+2*32000))<10**11
assert exp_lower(28)>3*10**11
assert 200+1+28<250
assert exp_lower(12)>8*1000
assert 10**6*F(9,3)<10**7 and 3*(200+1)+1<1000
assert 13*(5+1)**2==468
K=60**468*1000*(1+3*1000*10**7)**5
assert K<10**888
assert 3*250+1000==1750
assert exp_lower(F(5,2))>10 and exp_lower(2)>6
# log(1+T)<= log B+(1+T)/B-1 at B=6*10^888, T=log X.
assert 24+3500*10**888+6*10**888*(2+888*F(5,2))+1<10**893
assert 10**22*(1+10**893)<10**1000
assert 8*(1<<12000)<10**(500+3120)
assert 10**22*(1+3120*F(5,2))<10**26
print(json.dumps({"models":4,"stable_Faltings_abs_lt":200,"base_field_degree":3,"basis_rank":3,"abelian_factors":5,
 "quotient_codimension":1,"log_ai":10**7,"a_lt":1000,"coefficient_multiplier_digits":len(str(K)),
 "initial_log_of_squared_center_lt_power10":893,"initial_coeff_lt_power10":500,"large_scale_bits":12000,
 "intermediate_squared_center_lt_power10_if_minimum_passes":3120,"medium_coeff_lt_power10":13,"medium_scale_bits":280},indent=2))
