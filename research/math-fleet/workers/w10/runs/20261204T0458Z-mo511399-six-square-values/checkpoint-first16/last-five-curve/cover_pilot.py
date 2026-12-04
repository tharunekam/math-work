"""Small primitive-line scan on one chosen conic in each extra Selmer coset."""
from math import gcd,isqrt
from fractions import Fraction
from pathlib import Path
from sympy import symbols
from sympy.solvers.diophantine.diophantine import diop_ternary_quadratic
import json
e=[-119191,-1183924204,-119191*1183924204];x,y,z=symbols('x y z',integer=True);rows=[]
for coset,ds in [(1,[14660493,410,3575730]),(2,[3531748521,579921,114304169]),(3,[745921,45733,13717])]:
 a,b,c=ds;qt,qu,qv=map(int,diop_ternary_quadratic((e[0]-e[1])*x*x+a*y*y-b*z*z))
 assert (e[0]-e[1])*qt*qt+a*qu*qu-b*qv*qv==0
 hits=set();cases=0;bound=350
 for n in range(1,bound+1):
  for m in range(-bound,bound+1):
   if gcd(m,n)!=1:continue
   form=a*m*m-b*n*n;dot=a*qu*m-b*qv*n
   t=qt*form;u=qu*form-2*dot*m;v=qv*form-2*dot*n
   if not t:continue
   w2=(a*u*u+(e[0]-e[2])*t*t)*c;cases+=1
   if w2>=0 and isqrt(w2)**2==w2:
    X=Fraction(a*u*u,t*t)+e[0]
    Y2=(X-e[0])*(X-e[1])*(X-e[2])
    assert isqrt(Y2.numerator)**2==Y2.numerator and isqrt(Y2.denominator)**2==Y2.denominator
    hits.add(str(X))
 rows.append(dict(coset=coset,squareclasses=ds,chosen_conic_point=[qt,qu,qv],parameter_bound=bound,tested=cases,hits=sorted(hits)))
Path(__file__).with_name('cover-pilot.json').write_text(json.dumps(rows,indent=2)+'\n');print([(r['tested'],r['hits']) for r in rows])
