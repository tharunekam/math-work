# Discovery of exact unique-line reflection parameters, Python 3 + sympy.
from fractions import Fraction as F
from itertools import product
from math import gcd,lcm
from sympy import factorint,sqrt_mod
from sympy.ntheory.modular import crt
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def sc(a,k):return a[0]*k,a[1]*k
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def norm(a):return a[0]**2+a[1]**2
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def gp(xs):
 a=(1,0)
 for b in xs:a=mul(a,b)
 return a
def solve(U,h,g,k,T):
 Q=norm(U[h]);A=sc(U[k],Q);B=mul(mul(U[h],U[h]),conj(U[g]));C=sub(sub(sc(U[h],2*Q),A),B);D=det(A,B)
 if not D:return None
 rhs=mul((-2*T,T*T-1),C)
 return F(-det(A,rhs),D),F(det(rhs,B),D)
def orient(Uh,y,Q):
 if gcd(y.denominator,Q)!=1:return False
 v=y.numerator*pow(y.denominator,-1,Q)%Q
 return all(t%Q==0 for t in mul((v,1),conj(Uh)))
def roots(polys,Q):
 D=lcm(*(x.denominator for p in polys for x in p));P=[[int(x*D) for x in p] for p in polys];res=[]
 if gcd(D,2*Q*Q)!=1:return []
 for p,e in factorint(D).items():
  p=int(p);v=p**int(e)
  if v<50000:rt=[t for t in range(v) if all((a*t*t+b*t+c)%v==0 for a,b,c in P)]
  elif e==1:
   a,b,c=next((a,b,c) for a,b,c in P if a%p or b%p or c%p)
   if a%p:rt=[int((z-b)*pow(2*a,-1,p)%p) for z in sqrt_mod((b*b-4*a*c)%p,p,all_roots=True)]
   elif b%p:rt=[-c*pow(b,-1,p)%p]
   else:rt=[]
   rt=[t for t in rt if all((a*t*t+b*t+c)%v==0 for a,b,c in P)]
  else:return []
  if not rt:return []
  res.append((v,rt))
 return [(int(crt([2*Q*Q]+[v for v,rt in res],[0]+list(ts))[0]),2*Q*Q*D) for ts in product(*(rt for v,rt in res))]
if __name__=="__main__":
 for factors in [[(1,2),(3,2),(1,10),(3,10)],[(1,2),(3,2),(1,10),(3,10),(5,2)],[(1,2),(3,2),(1,10),(3,10),(7,2)]]:
  U=[gp(w) for w in product(*[(f,conj(f)) for f in factors])];Q=norm(U[0]);eligible=0;ans=[]
  for h,g,k in product(range(len(U)),repeat=3):
   if h==g or h==k or dot(U[h],U[g])==dot(U[h],U[k]):continue
   yz=solve(U,h,g,k,Q*Q)
   if yz is None or not(orient(U[g],yz[0],Q) and orient(U[k],yz[1],Q)):continue
   eligible+=1
   polys=[(-x,y,x) for x,y in zip(solve(U,h,g,k,0),solve(U,h,g,k,1))]
   for t,M in roots(polys,Q):
    t+=M;y,z=solve(U,h,g,k,t)
    if y.denominator==1 and z.denominator==1 and orient(U[g],y,Q) and orient(U[k],z,Q) and gcd(int(y)*int(z),1+t*t)==1:
     ans.append((h,g,k,t,int(y),int(z),M));break
  print(factors,eligible,len(ans),ans[:2])
