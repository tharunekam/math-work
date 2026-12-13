from fractions import Fraction as F
import json, sys
h=F(23,160); c=2*h; eps=F(1,1200); D=9600
# Taylor alternating lower bound for cos on [0,1].
def lower_cos(x): return 1-x*x/2+x**4/24-x**6/720
checks={
 'general_angle': lower_cos(F(89,100)) > F(5,8),
 'short_angle': lower_cos(F(94,100)) > F(7,12),
 'short_pair_cos': (F(101,100)**2+F(1,3))**2 < (F(7,12)*2*F(101,100))**2*F(4,3),
 'seven_angle_sum': 5*F(89,100)+2*F(94,100)>F(44,7),
 'eight_angle_sum': 8*F(89,100)>F(44,7),
 'cap_derivative': (4*h)**2 < (F(4,3)-(1+eps)**2)/(1+eps)**2,
 's0_bound': 1-3*F(1732,1000)/(2*F(22,7))<F(174,1000),
 'g_derivative': 2-F(3,2)*F(101,100)**2-F(174,1000)>F(295,1000),
 'seven_gap': 2*F(295,1000)*F(1732,1000)*F(1,100)>6*c*eps,
}
for q,target in [(F(1,16),F(3,16)),(F(1,14),F(1,6)),(F(1,10),F(1,10)),(F(1,9),F(1,14)),(F(121,1000),F(1,19))]:
 checks[f'absorption_{q}']=8*q>=F(1,2)
 checks[f'matching_{q}']=(1-q/h*(1+F(1,D)))/3>target
# Shortening: n(a0+ 2h*(3/4)*10/D) <= pi*(D+2r)^2/4.
# a= (2h*(3/4)*10)/a0 = 4.3125/sqrt(3).
delta=F(17,200); anum=4*h*F(3,4)*10
checks['positive_linear_coefficient']=(anum-4)/F(1733,1000)-2*delta>0
checks['shortening'] = ((anum-4)/F(1733,1000)-2*delta)*D-2*delta*anum/F(1732,1000)-F(4,3)>0
checks['sqrt3_lower']=F(1732,1000)**2<3
checks['sqrt3_upper']=F(1733,1000)**2>3
assert all(checks.values()), checks
print(json.dumps({'python':sys.version.split()[0],'checks':checks,'passed':len(checks)},indent=2))
