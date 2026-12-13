from fractions import Fraction as F
import json, platform
r = F(433,250)
pi = F(22,7)
m = F(1,3)-r/(2*pi)
h = (F(2,3)-F(1001,1000)**2/2-F(29,500))*r/2
D = 24000000
b = F(27,2000)/F(9,10)*(1+F(1,D))
q = F(500,651)*(1+F(1,D))
a = 2*F(93,1000)*14*(1-F(1,60)-F(3,16))
assert m<F(29,500) and h>F(93,1000) and b<F(2,125) and q<F(769,1000)
assert (1-F(2,125)-F(769,1000))/3>F(1,14)
assert a==F(41447,20000) and a/F(87,100)>F(238,100) and a/F(433,500)<F(5,2)
assert 4/r<F(232,100) and F(100,25)-F(1,20)-F(4,3)>0
assert r*r<3<F(174,100)**2 and F(314,100)/(2*F(174,100))>F(9,10)
print(json.dumps({'python':platform.python_version(),'m_upper':str(m),'h_lower':str(h),'bad_fraction_upper':str(b),'denominator_charge_upper':str(q),'shortening_coefficient':str(a),'result':'all exact rational comparisons passed'},indent=2))
