"""Independent single-prime saturation and character certificate for j=-309."""
from collections import Counter
from pathlib import Path
import json
import math

p=139
m=69
f=[100,-27248,2290740,-64182488,-795343]
L=100
roots=[5,54,102,121]
units=[[2,17,101,61],[72,110,108,3]]
alpha=[77,51,37,45]
worker=Path(__file__).resolve().parents[3]
log=(worker/'verification/304-309-units/m309_1/m309_1.log').read_text()
reported=[json.loads(s.strip()) for s in log.splitlines() if s.lstrip().startswith('["prime",')]
native=next(rows for _,prime,rows in reported if prime==p)
assert native==[list(row) for row in zip(roots,*units,alpha)]
field=next(s for s in log.splitlines() if s.lstrip().startswith('["field",'))
assert json.loads(field.split('],',1)[0].lstrip()[len('["field",'):]+']')==f
assert ', 1, 100,' in field or ',1,100,' in field.replace(' ','')
logs={pow(2,k,p):k for k in range(p-1)}
assert len(logs)==138 and math.gcd(3*23,2)==1
vectors=[[logs[u[i]] for u in units] for i in range(2)]
det=vectors[0][0]*vectors[1][1]-vectors[0][1]*vectors[1][0]
assert vectors==[[1,85],[107,25]] and math.gcd(det,m)==1
def chi(coords):
    x,y,z=coords[:3]
    return pow(z,13,p)*pow(x*x*y**3,-1,p)%p
def form(s,t): return sum(c*s**(4-i)*t**i for i,c in enumerate(f))%p
def evaluation(s,t): return [(L*s-r*t)%p for r in roots]
assert [chi(v) for v in [*units,alpha]]==[1,1,69]
points=[(s,t) for s in range(p) for t in range(p) if form(s,t)==1]
counts=Counter(chi(evaluation(s,t))**2%p for s,t in points)
assert len(points)==132 and len(counts)==48 and counts[35]==0
ctrl=(-3,1)
assert form(*ctrl)==1
normalized=[x*pow(u*u*v**3,-1,p)%p for x,u,v in zip(evaluation(*ctrl),*units)]
assert normalized==[123,132,6,65] and chi(normalized)**2%p==5 and counts[5]==4
exceptional=[]
for s,t in [(x,1) for x in range(p)]+[(1,0)]:
    w=evaluation(s,t); h=form(s,t)
    if (w[2]**26-35*w[0]**4*w[1]**6*h**4)%p==0:
        exceptional.append((s,t,h,pow(h,69,p)))
assert exceptional==[(22,1,60,138),(45,1,110,138),(115,1,0,0)]
print(f'determinant {det}; ranks mod 3 and 23 full; 132 points; 0 at target 35, 4 at positive control 5')
