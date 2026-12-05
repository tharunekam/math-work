from math import isqrt
from middle import pell
from middle_cf import solutions
for D in range(1, 61):
    for norm in range(-41, 42):
        if not norm: continue
        direct = {(isqrt(t), z) for z in range(1, 181) if (t:=D*z*z+norm)>0 and isqrt(t)**2==t}
        assert solutions(D,norm,180)==direct
for x in range(1,101):
    for norm in (2*x+1,4-5*x):
        assert solutions(x,norm,10**30)==pell(x,norm,10**30)
print('Verified direct enumeration on 4920 equations and independent Pell classes on 200 equations.')
