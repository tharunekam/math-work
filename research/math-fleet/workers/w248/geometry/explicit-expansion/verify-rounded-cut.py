from fractions import Fraction as F
from math import factorial

def exp_low(x,k):
    return sum(x**i/factorial(i) for i in range(k+1))
def atan_series(x,k):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(k))

pi_low=16*atan_series(F(1,5),8)-4*atan_series(F(1,239),3)
assert pi_low>F(314159,100000)
assert F(12533,10000)**2<pi_low/2
assert exp_low(F(975,2048),7)>F(100000,62122)
assert exp_low(F(69315,100000),8)>2
assert F(12533,10000)*F(37878,100000)/F(269315,100000)>F(141,800)
L=F(35112,10000)
assert exp_low(2*L,24)>F(58**2,3)
H=F(141,800)*(F(314159,300000)-F(1,29))-F(1,29)
h=F(379,10000)
assert H/(L+2*H)>h
assert h*(1+h)**88>1 and h*(1+h)**87<1
print('signed boundary',h,'strict stride',89,'largest needed witness window',177)
