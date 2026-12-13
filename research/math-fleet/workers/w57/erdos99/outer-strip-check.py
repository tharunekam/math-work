from fractions import Fraction as F
import json, platform
c=F(21,10); beta=F(21,1000); h=F(23,160); D=9600
lo,hi=F(1732,1000),F(1733,1000)
checks={'sqrt3_lower':lo**2<3,'sqrt3_upper':hi**2>3,'projection':(2+lo)/4>F(20,21)**2,'t_lower':F(1,3)-F(24,100)**2>F(1,4),'positive_f':1-c*F(24,100)/(1-2*F(24,100))>0}
lower=F(0); error=F(0)
for j in range(1,25):
 a,b=F(j-1,100),F(j,100)
 lower+=lo*(b*b-a*a)*(1-c*b/(1-2*b))/2
 error+=12*c*b*(b*b-a*a)
checks['strip_beta']=lower>beta
checks['strip_error']=error<F(1,4)
factor=1-beta*lo+F(1,D)+F(2,12*D)
checks['factor']=factor<F(964,1000)
for q,m in [(F(1,16),F(19,100)),(F(1,14),F(1,6)),(F(1,10),F(1,10)),(F(1,9),F(1,12)),(F(1,8),F(1,19))]:
 checks[f'absorption_{q}']=8*q>=F(1,2)
 checks[f'matching_{q}']=(1-q/h*F(964,1000))/3>m
x=F(13,100); amax=F(43125,10000)/lo
slope=F(3125,10000)/hi+4*beta-2*x
checks['shortening_slope']=slope>0
checks['shortening']=slope*D-2*x*amax-F(4,3)-F(1,3)>0
checks['collinear_competitor']=F(3,4)*(D-x)**2>D+1 # D>=9600 by monotonicity of the difference
assert all(checks.values()),checks
print(json.dumps({'python':platform.python_version(),'checks':checks,'strip_lower_approx':float(lower),'error_upper_exact':str(error),'factor_upper_exact':str(factor),'exit_code':0},indent=2))
