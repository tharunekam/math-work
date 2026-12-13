from fractions import Fraction as F
import json, platform
c,C,beta,h=F(21,10),F(20,21),F(23,500),F(23,160)
D=9600; lo,hi=F(1732,1000),F(1733,1000); s=F(38,100)
checks={'sqrt3_lower':lo**2<3,'sqrt3_upper':hi**2>3,'projection':(2+lo)/4>C**2,'t_lower':F(1,3)-s*s>F(4,25),'r_plus_t':s*s<2/hi-1,'positive_f':1-c*s/(C-s*s)>0}
lower=F(0); error=F(0)
for j in range(1,39):
 a,b=F(j-1,100),F(j,100)
 lower+=lo*(b*b-a*a)*(1-c*b/(C-b*b))/2
 error+=F(5,4)*(b*b-a*a)*12*c*b*(1+2*b/(C-b*b))
checks['strip_beta']=lower>beta
checks['strip_error']=error<2
factor=1-beta*lo+F(1,D)+F(4,3*D)
checks['factor']=factor<F(921,1000)
for q,m in [(F(1,16),F(199,1000)),(F(1,14),F(9,50)),(F(1,10),F(1,9)),(F(1,9),F(1,11)),(F(1,8),F(1,16)),(F(131,1000),F(1,19))]:
 checks[f'absorption_{q}']=8*q>=F(1,2)
 checks[f'matching_{q}']=(1-q/h*F(921,1000))/3>m
x=F(9,50); amax=F(43125,10000)/lo
slope=F(3125,10000)/hi+4*beta-2*x
checks['shortening_slope']=slope>0
checks['shortening']=slope*D-2*x*amax-F(4,3)-F(8,3)>0
checks['collinear_competitor']=F(3,4)*(D-x)**2>D+1
assert all(checks.values()),checks
print(json.dumps({'python':platform.python_version(),'checks':checks,'strip_lower_approx':float(lower),'error_upper_approx':float(error),'factor_upper_exact':str(factor),'exit_code':0},indent=2))
