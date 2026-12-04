"""Add the explicitly halved Diophantine point before a bounded lattice scan."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,gcd
import sys,json,time,hashlib
from pilot import source_case
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'elliptic-search'))
from pell_ec import Curve,point

def half_point(a,b,c):
 r,s,t=[isqrt(v+1) for v in [a*b,a*c,b*c]]
 assert r*r==a*b+1 and s*s==a*c+1 and t*t==b*c+1
 X=1+r*s+r*t+s*t
 Y=(r+s+t)*(r*s+r*t+s*t)-r*s*t
 C=Curve(a,b,c);Q=(F(X),F(Y));S=(F(1),F(r*s*t))
 assert Y*Y==X**3+C.a2*X**2+C.a4*X+C.d**2
 assert C.add(Q,Q)==S
 return Q,S

def search(a,b,c,radius,primitive=False):
 C=Curve(a,b,c);P=point(0,a,b,c);Q,S=half_point(a,b,c)
 ts=[None,(F(-a*b),F(0)),(F(-a*c),F(0)),(F(-b*c),F(0))]
 ms=[]
 for B in [P,Q]:
  m={0:None}
  for i in range(1,radius+1):m[i]=C.add(m[i-1],B);m[-i]=C.neg(m[i])
  ms.append(m)
 scale=gcd(gcd(a,b),c) if primitive else 1
 aa,bb,cc=a//scale,b//scale,c//scale
 seen=set();hits={};d=C.d
 for i in range(radius+1):
  for j in range(-radius+i,radius-i+1):
   if i==0 and j<0:continue
   R=C.add(ms[0][i],ms[1][j])
   for h,T in enumerate(ts):
    V=C.add(R,T)
    if not V or V[0] in seen:continue
    seen.add(V[0]);x=scale*V[0]/d
    if x<=0 or x.denominator!=1:continue
    x=int(x);y=isqrt((aa*x+1)*(bb*x+1)*(cc*x+1))
    assert y*y==(aa*x+1)*(bb*x+1)*(cc*x+1)
    hits[x]={'y':str(y),'coefficients':[i,j,h]}
 return {'triple':[aa,bb,cc],'original_triple':[a,b,c],'scale':scale,'radius':radius,'distinct_x_checked':len(seen),'positive':{str(k):v for k,v in sorted(hits.items())},'half_Q':[str(q) for q in Q],'double_Q':[str(q) for q in S]}

if __name__=='__main__':
 radius=int(sys.argv[1]) if len(sys.argv)>1 else 12
 started=time.monotonic();out=search(5,115,19726599787079129775103071759543738099950374011720,radius)
 out['elapsed_seconds']=time.monotonic()-started
 out['scope']='L1 ball in P=(0,1) and the displayed half of the Diophantine point, plus2-torsion. No full Mordell-Weil-basis or completeness claim.'
 Path(__file__).with_name('half-radius-'+str(radius)+'.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps(out))
