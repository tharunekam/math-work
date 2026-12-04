"""Coarse common Gaudron constants and both global-to-lattice transitions."""
from fractions import Fraction as F
from math import factorial
import json
import sys
sys.set_int_max_str_digits(0)
def elow(t):return sum(F(t)**j/factorial(j)for j in range(120))
r=F(5,4)
assert r**5>3
for a,b in [(1,3),(3,4)]:
    assert (b-F(2,5))**5>a**5*F(b,a)**3
    assert 54*a*a*r**5+80*a*b*r**4+150*a*b*r*r+16*a*b<7000
    assert 5*a*3*r*r*4+8*b<100**2
    assert 16*a*b*r*r+48*a*a*r**3+30*a*b+48*a*a*r+48*a*b<5000
    assert 1+F(max(9*b*b,50*a*b),9*a*a)<68
    assert 2*9*a*a*68<12000
assert elow(F(19,2))>12000 and elow(F(7,5))>4
assert F(3,2)*F(19,2)+F(7,5)<16 and elow(3)>18
assert 2*(16+96*3*3)<2000
assert elow(9)>5000
assert 9*50*19<100**2 and 9*50*3<100**2
assert 3*(F(30,100**2)+2*(3+2*100))<1300
assert 7*1300**2<elow(17) and 2000+1+17<2020
assert 3**2*35*2*10**2<300**2 and 9*280<5*1000
assert elow(7)>1000 and 5*(2000+1)+1<11000 and 11000<105**2
assert 13*(14+2)**2//2==1664
K=160**1664*105*(1+5*11000*1000)**7
assert K<10**3800 and 5*2020+11000<22000
assert elow(6)>300 and elow(F(5,2))>10 and elow(2)>5
assert 3800*F(5,2)+2<9600
assert 6+10**3800*(22000+5*9600)+1<10**3806
assert 1300**2*(1+10**3806)<10**4000
assert 30*(1<<34000)<10**(2000+2*4200)
assert 9*50*(3*4200*F(5,2)+19)<4000**2
assert 3*(F(30,100**2)+2*(3+2*4000))<50000
assert 30*(1<<96)<10**(5+2*13)
print(json.dumps(dict(field_degree=5,abelian_dimension=14,codimension=2,
  stable_faltings_abs_lt=2000,log_ai=1000,gaudron_a_lt=11000,
  gaudron_multiplier_digits=len(str(K)),initial_log_x_lt_power10=3806,
  large_coefficient_lt_power10=2000,post_large_center_lt_power10=4200,
  post_large_abel_coeff_norm_lt=4000,post_large_all_coeff_abs_lt=50000,
  final_center_lt_power10=13),indent=2))
