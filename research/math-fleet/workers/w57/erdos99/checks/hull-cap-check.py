"""Exact rational checks for HULL-CAP-RESIDUAL.md; not a geometric proof."""
from fractions import Fraction as F
import json, sys
c=F(23,80); h=c/2; beta=F(23,500); gamma=F(599,10000)
p_lo=F(314159,100000); p_hi=F(22,7)
s_lo=F(1732,1000); s_hi=F(173206,100000)
checks={}
def check(name, ok):
    assert ok, name
    checks[name]=True
check('sqrt3 lower',s_lo*s_lo<3)
check('sqrt3 upper',s_hi*s_hi>3)
check('cap angular cosine',F(5,8)**2<F(1,2))
residual=p_lo/9-s_hi/6-2*c/1200
check('additional hull residual',residual>gamma)
# Use r<1, sqrt(3)<2, pi>3 to bound last two terms.
f=1-beta*s_lo-gamma*s_lo/p_hi+F(7,3)/9600
f_bound=F(888,1000)
check('global factor',f<f_bound)
rows=[(F(1,16),F(51,250)),(F(1,14),F(93,500)),(F(1,10),F(1,8)),(F(1,9),F(1,10)),(F(1,8),F(3,40)),(F(17,125),F(1,19))]
for q,m in rows:
    check(f'absorption {q}',8*q>=F(1,2))
    check(f'matching {q}',(1-q*f_bound/h)/3>m)
check('shortening deficit',c*10*(1-F(3,12))==F(69,32))
x=F(21,100)
co=F(5,16)/F(1733,1000)+4*beta+4*gamma/p_hi-2*x
check('positive linear coefficient',co>0)
constant=-2*x*F(69,16)/s_lo-F(4,3)-F(8,3)
check('positive polynomial lower bound',9600*co+constant>0)
print(json.dumps({'python':sys.version.split()[0], 'scope':'rational constants only; pi bounds assumed', 'checks':checks,'passed':len(checks),'residual_lower':str(residual),'factor_upper':str(f),'shortening_linear_lower':str(co),'shortening_at_cutoff_lower':str(9600*co+constant)},indent=2))
