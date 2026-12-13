from fractions import Fraction as F
import json, sys
h=F(93,1000); c=2*h; D=9600
checks={}
checks['slope'] = F(497,1000)-F(174,1000)==F(323,1000)
checks['missing_degree'] = F(323,1000)*F(1732,1000)/3>c
checks['square_charge'] = F(323,1000)*F(1732,1000)/6>h
checks['sqrt3_bounds'] = F(1732,1000)**2<3<F(1733,1000)**2
checks['slope_at_cutoff'] = 2-F(3,2)*(1+F(1,1200))**2>F(497,1000)
checks['cap_slope_bound'] = 1-3*F(1732,1000)/(2*F(22,7))<F(174,1000)
rows=[(F(13,200),F(1,10)),(F(1,14),F(1,14)),(F(3,40),F(1,16)),(F(39,500),F(1,19))]
for q,m in rows:
    checks[f'absorb_{q}']=q*8*c>=h
    checks[f'matching_{q}']=(1-q/h*(1+F(1,D)))/3>m
# a=4.092/sqrt(3), delta=1/40; coefficient of D equals .092/sqrt(3)-.05.
delta=F(1,40)
a_upper=F(4092,1000)/F(1732,1000)
linear_lower=F(92,1000)/F(1733,1000)-2*delta
checks['shortening_linear_positive']=linear_lower>0
checks['shortening_polynomial_positive']=linear_lower*D-2*delta*a_upper-F(4,3)>0
assert all(checks.values()),checks
print(json.dumps({'python':sys.version.split()[0],'checks':checks,'passed':len(checks),'scope':'Exact rational constants only; not a proof of geometry.'},indent=2))
