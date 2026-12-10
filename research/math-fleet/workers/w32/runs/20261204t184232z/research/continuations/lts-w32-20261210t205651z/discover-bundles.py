# Common-buffer CRT search for multiple genuinely nonlocal reflected pin groups.
# Python 3 + sympy. Uses the functions in discover-reflections.py.
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name("discover-reflections.py"))).items() if not k.startswith("__")})
from random import Random

FACS=[[(1,2),(3,2),(1,10),(3,10),(5,2)],[(1,2),(3,2),(1,10),(3,10),(7,2)],[(1,2),(3,2),(1,10),(3,10),(5,2),(7,2)]]
def merge(a,M,b,N):
 g=gcd(M,N)
 if (b-a)%g:return None
 n=N//g
 k=(b-a)//g*pow(M//g,-1,n)%n if n!=1 else 0
 return (a+M*k)%lcm(M,N),lcm(M,N)
def options(factors):
 U=[gp(x) for x in product(*[(f,conj(f)) for f in factors])];Q=norm(U[0]);m=len(U)
 groups=[];count=0
 for h,g,k in product(range(m),repeat=3):
  if h==g or h==k or dot(U[h],U[g])==dot(U[h],U[k]):continue
  r=solve(U,h,g,k,Q*Q)
  if r is None or not(orient(U[g],r[0],Q) and orient(U[k],r[1],Q)):continue
  count+=1
  polys=[(-x,y,x) for x,y in zip(solve(U,h,g,k,0),solve(U,h,g,k,1))]
  rs=roots(polys,Q)
  if not rs or h>=m//2:continue
  groups.append((h,g,k,rs))
 return U,Q,groups,count
def valid(U,Q,T,triples):
 m=len(U);q=1+T*T;ps=[]
 for h,g,k in triples:
  yz=solve(U,h,g,k,T)
  if yz is None or any(v.denominator!=1 for v in yz):continue
  y,z=map(int,yz)
  if gcd(y*z,q)!=1 or not(orient(U[g],F(y),Q) and orient(U[k],F(z),Q)):continue
  def B(g,y,sg):return mul(U[g],((q-2)*y,q*q+sg*2*T*y))
  a,b=B(g,y,1),B(k,z,-1)
  if a==b:continue
  def member(p):return [(u,sg) for u in range(m) for sg in [-1,1] if det(sub(p,B(u,0,sg)),sub(B(u,1,sg),B(u,0,sg)))==0]
  if member(a)!=[(g,1)] or member(b)!=[(k,-1)]:continue
  if max(norm(a),norm(b))>=(Q*q)**4:continue
  ps.append((h,g,k,y,z))
 return ps
if __name__=="__main__":
 for f in FACS:
  U,Q,groups,count=options(f);m=len(U);print("groups",f,Q,count,len(groups),flush=True)
  triples=[(h,g,k) for h,g,k,_ in groups];best=None;rng=Random(661)
  for trial in range(100):
   gs=groups[:];rng.shuffle(gs);a,M=0,2*Q*Q;chosen=[];seen=set()
   while gs:
    gs.sort(key=lambda row:row[0] in seen)
    h,g,k,rs=gs.pop(0);rs=rs[:];rng.shuffle(rs)
    for b,N in rs:
     u=merge(a,M,b,N)
     if u is not None:a,M=u;chosen.append((h,g,k));seen.add(h);break
   for j in range(1,5):
    T=a+j*M;val=valid(U,Q,T,triples)
    score=(len(set(x[0] for x in val)),len(val),-T.bit_length())
    if best is None or score>best[0]:best=(score,T,M,val,chosen)
  print("BEST",best,flush=True)
