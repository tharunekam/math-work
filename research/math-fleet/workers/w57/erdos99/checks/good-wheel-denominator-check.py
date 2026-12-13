from fractions import Fraction as F
import json, platform
D = 24_000_000
h = (F(2,3)-F(1001,1000)**2/2)*F(433,500)
assert h>F(143,1000)
assert F(22,7)/6+F(5,1200)<F(8,15)
assert 1-F(8,15)**2/2==F(193,225)>F(5,6)
b = F(27,2000)/F(9,10)*(1+F(1,D))
assert b<F(2,125)
q10 = F(100,143)*(1+F(1,D))
q14 = F(1000,2002)*(1+F(1,D))
assert q10<F(7,10) and q14<F(1,2)
s = (1-F(6,125)-F(7,10))/3
m = (1-F(6,125)-F(1,2))/6
assert s==F(21,250)>F(1,12) and m==F(113,1500)>F(1,14)
a = 2*F(143,1000)*10*(1-F(3,60)-F(3,14))
assert a==F(14729,7000)
assert a/F(87,100)>F(238,100) and a/F(433,500)<F(5,2)
assert 4/F(433,250)<F(232,100)
assert F(100,25)-F(1,20)-F(4,3)>0
assert F(433,250)**2<3<F(174,100)**2 and F(314,100)/(2*F(174,100))>F(9,10)
print(json.dumps({'python':platform.python_version(),'full_cap_derivative_lower':str(h),'bad_fraction_upper':str(b),'Q10_charge_upper':str(q10),'Q14_charge_upper':str(q14),'cover_fraction_lower':str(s),'matching_fraction_lower':str(m),'shortening_coefficient':str(a),'result':'all exact rational comparisons passed'},indent=2))
