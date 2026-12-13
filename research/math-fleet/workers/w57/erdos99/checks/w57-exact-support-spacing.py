from fractions import Fraction as F
from math import isqrt
import json, platform

# All assertions use rational/integer arithmetic; pi < 22/7 is an input.
N = 64
A = F(22, 7*N)
C = 1 - A*A/2
c = 2/C
scale = 10**6

def down(x):
    assert x >= 0
    return F(isqrt(x.numerator*scale**2//x.denominator), scale)

lower = F(0)
upper = F(0)
for j in range(1, 477):
    a, b = F(j-1,1000), F(j,1000)
    tu = down(F(1,3)-a*a)+F(1,scale)
    tl = down(F(1,3)-b*b)
    d = b*b/(down(F(1,3))+tl)
    h = C*down(1-d*d)-A*d
    f = 1-c*b/h
    assert tl > 0 and h > 0 and f > 0
    lower += (b*b-a*a)/2/tu*f
    upper += (b*b-a*a)/2/tl*N*c*b*(1+2*b/h)
beta, gamma = F(787,10000), F(599,10000)
assert lower > beta and upper < 19
fmax = 1-beta*F(1732,1000)-gamma*F(1732,1000)/F(22,7)+(1+F(38,3))/9600
assert fmax < F(8322,10000)
rows = [(F(1,16), F(212,1000)),(F(1,14), F(195,1000)),(F(1,10), F(14,100)),(F(1,9), F(118,1000)),(F(1,8), F(92,1000)),(F(29,200), F(1,19))]
for q,m in rows:
    assert 8*q >= F(1,2)
    assert (1-q*F(8322,10000)/F(23,160))/3 > m
x = F(28,100)
lin = F(5,16)/F(1733,1000)+4*beta+4*gamma/F(22,7)-2*x
const = -2*x*F(43125,10000)/F(1732,1000)-F(4,3)-F(76,3)
assert lin > 0 and 9600*lin+const > 0
print(json.dumps({'python':platform.python_version(),'intervals':476,'lower_floor_1e6':int(lower*scale),'upper_ceil_1e6':int(upper*scale)+1,'f_upper_ceil_1e6':int(fmax*scale)+1,'matching_rows':[[str(q),str(m)] for q,m in rows],'shortening_margin_floor':int(9600*lin+const),'status':'passed'}, indent=2))
