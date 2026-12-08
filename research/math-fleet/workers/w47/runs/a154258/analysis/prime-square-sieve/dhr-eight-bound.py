"""Verify the dimension-two weighted-sieve constants with rational interval arithmetic."""
from fractions import Fraction as Q
from math import factorial
import json

def simple_log(x,terms=32):
    assert 1<=x<=2
    w=(x-1)/(x+1)
    s=2*sum(w**(2*j+1)/(2*j+1) for j in range(terms))
    return s,s+2*w**(2*terms+1)/((2*terms+1)*(1-w*w))
def log_range(x):
    x=Q(x);k=0
    while x>2:x/=2;k+=1
    a,b=simple_log(x);lo,hi=simple_log(Q(2))
    return a+k*lo,b+k*hi
def outward(value,scale,upper=False):
    unit=value*scale
    return -((-unit.numerator)//unit.denominator) if upper else unit.numerator//unit.denominator
h=sum(Q(1,n) for n in range(1,129))
gamma_min=h-log_range(129)[1]
assert gamma_min>Q(57,100)
exp_min=sum(Q(114,100)**n/factorial(n) for n in range(14))
assert 8*exp_min>25
beta_hi=Q(427,100);xi=Q(5);zeta=Q(47,100);mu=Q(401,100)
fmin=Q(50,25)*(log_range((xi-1)/(beta_hi-1))[0]+1/(beta_hi-1)-1/(xi-1))
assert fmin>Q(514,1000)
upper=(1+zeta)*mu-3-(mu-2)*zeta/xi+(2+zeta*(1-fmin))*log_range(xi/zeta)[1]
assert upper<Q(798,100)
tau=Q(1,2);v=(xi+xi/zeta-1)/tau;u=(zeta+1-zeta/xi)/tau
assert u>1/tau and v>u and 1/v>Q(1,30)
print(json.dumps({'Euler_gamma_lower_millionths':outward(gamma_min,10**6),'eight_exp_2gamma_lower_millionths':outward(8*exp_min,10**6),
    'f2_5_lower_millionths':outward(fmin,10**6),'weighted_threshold_upper_millionths':outward(upper,10**6,True),
    'zeta':str(zeta),'xi':str(xi),'tau':str(tau),'mu':str(mu),'v':str(v),'u':str(u),
    'rough_cutoff_exponent_before_log_loss':str(1/v),'number_of_factors':8,'exit':0},indent=2))
