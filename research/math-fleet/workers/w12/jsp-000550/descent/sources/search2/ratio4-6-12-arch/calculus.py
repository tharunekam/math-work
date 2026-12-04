"""Uniform rational constants shared by the integer ratios 4, 6 and 12."""
from fractions import Fraction as F
from math import factorial, isqrt
import json
import sys
sys.set_int_max_str_digits(0)
def exp_lower(t):
    t = F(t)
    return sum(t**j / factorial(j) for j in range(80))

# Uniform signed pole and differential bounds from the quintic product.
assert 12 < 2**5
assert F(60, 5)+F(48, 5*9) < 14
assert F(3,5)**5*4**2>1   # a^-2 < 3/5 for every a^5>=4.
assert 54*2**5 + 80*12*2**4 + 150*12*2**2 + 16*12 < 25000
assert 25 * (4*F(2,5))**2 - F(25000*14,100**2) > 1
assert 5*12*14+8*12 < 100**2 # negative pole remains negative at P
# Branch differences and Faltings height, without small denominators.
assert max(9*12**2,50*12,16*12)//9+1==145
assert 2*9*145==2610
assert exp_lower(8)>2610 and exp_lower(F(7,5))>4
assert F(3,2)*8+F(7,5)<14 and exp_lower(3)>16
assert 2*(14+96*3*3)<2000
# y/x < a < 2, so a primitive integral Kummer tuple has fourth entry absolute
# value bounded by (16*r*4+48*8+30*r+48*2+48*r)*x^3 for x>=1.
assert 16*12*4+48*8+30*12+48*2+48*12 < 5000
assert exp_lower(9)>5000
# The deliberately coarse thresholds below are checked on each target.
assert 10**6*(9+100) < 11000**2
assert 3*10**6 < 11000**2
assert 64*(F(56,100**2)+64*(1+3*11000)) < 200_000_000
assert 2**16 * 2 * 56**2 < 21000**2
assert exp_lower(10) > 21000 and exp_lower(41) > 9*200_000_000**2
assert 2000+1+41 < 2050
assert 2**20*F(9,5)<2**22
assert 1000<2**22 and 5*(2000+1)+1 < 11000 and 11000 <105**2
assert 5*2050+11000<22000
assert exp_lower(F(5, 2)) > 10 and exp_lower(2) > 5
out={}
for ratio,count,bound,bits in [(4,8,2600,48000),(6,9,3200,60000),(12,9,3200,60000)]:
    g=2*count
    r=(g+2)
    exponent=13*r*r//2
    K=(10*r)**exponent * 105*(1+5*11000*2**22)**count
    kdigits=len(str(K))
    assert kdigits in (4843,6087)
    assert K < 10**kdigits
    assert 10+22000*10**kdigits+5*10**kdigits*(2+kdigits*F(5,2))+1 < 10**(kdigits+6)
    assert 200_000_000**2 * (1+10**(kdigits+6)) < 10**(2*bound)
    assert 56 * (1<<bits) < 10**(bound+2*7500)
    assert 10**6*(3*7500*F(5,2)+9+100)<240000**2
    assert 64*(F(56,100**2)+64*(1+3*240000)) < 10**10
    out[ratio]={"rank":count-3, "gaudron_abelian_dimension":g,
       "gaudron_c_exponent":exponent,"K_decimal_digits":kdigits,
       "initial_log_x_lt_power10":kdigits+6,"initial_row_lt_power10":bound,
       "large_scale_bits":bits, "intermediate_x_lt_power10_if_lll_passes":7500,
       "intermediate_row_lt_power10":10, "small_scale_bits":208,
       "final_x_lt_power10_if_lll_passes":len(str(isqrt((56*(1<<208)+10**10-1)//10**10)+1))}
print(json.dumps(out,indent=2))
