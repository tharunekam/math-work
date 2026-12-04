from fractions import Fraction as F
from pathlib import Path
from math import prod
from sympy import factorint,integer_nthroot
import json,sys
p=Path(__file__).resolve().parent
orig=(F(71,288),F(59,96),F(131,144))
rows=[]
for line in Path(sys.argv[1]).read_text().splitlines():
 d,a,b,c,q=map(int,line.split())
 if d==1:rows.append(tuple(F(v,q) for v in (a,b,c)))
jobs=[]
for x in orig:
 gap=1-x**3;num=gap.numerator;den=gap.denominator
 factors=factorint(num);d=prod(int(l)**(e%3) for l,e in factors.items())
 scale3=gap/F(d);k=int(integer_nthroot(scale3.numerator,3)[0]);j=int(integer_nthroot(scale3.denominator,3)[0]);scale=F(k,j)
 assert scale**3*d==gap
 pts=[]
 for row in rows:
  if x not in row:continue
  u,v=(y/scale for y in row if y!=x)
  X=12*d/(u+v);Y=36*d*(u-v)/(u+v)
  assert X.denominator==Y.denominator==1 or Y*Y==X**3-432*d*d
  assert Y*Y==X**3-432*d*d
  pts.append({'roots':[str(z) for z in row if z!=x],'point':[str(X),str(Y)]})
 jobs.append({'axis':str(x),'d':d,'scale':str(scale),'visible':pts})
(p/'selected_axes.json').write_text(json.dumps(jobs,indent=2)+'\n')
with (p/'selected_axes.gp').open('w') as f:
 for job in jobs:
  pts='['+','.join('['+','.join(r['point'])+']' for r in job['visible'])+']'
  d=job['d']
  print(f'd={d}; E=ellinit([0,0,0,0,-432*d^2]); G={pts}; if(!vecmin(vector(#G,i,ellisoncurve(E,G[i]))),error("curve mismatch")); R=ellrank(E,1,G); print("axis ",d," visible ",#G," rank ",R," tors ",elltors(E));',file=f)
 print('quit;',file=f)
