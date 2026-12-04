from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from itertools import product
root=Path(__file__).resolve().parents[2];L=(root/'w14_constructive/weighted_rank4_model.tsv').read_text().splitlines()
d=int(L[0]);a=(d*d-1)//4
Q=[tuple(map(F,l.split())) for l in L[4:6]]
def vals(q,x,y,z,M):
 X,Y=q;h=isqrt(X.denominator)
 b=int(Y*h**3)*z-h**3*(8*y+4*z)
 k=4*h*h*x-int(X*h*h)*z
 return (b**3-3*int(X*h*h)*b*k*k-2*int(Y*h**3)*k**3)%M
def allpoints(p,M):
 roots={}
 for y in range(M):roots.setdefault((y*y+y)%M,[]).append(y)
 for x in range(M):
  for y in roots.get((x**3+a)%M,[]): yield x,y,1
 for x in range(0,M,p):
  z=0
  for _ in range(6):
   z=(z-(z+z*z-a*z**3-x**3)*pow((1+2*z-3*a*z*z)%M,-1,M))%M
  assert (z+z*z-a*z**3-x**3)%M==0
  yield x,1,z
for p,M in [(2,8192),(3,2187)]:
 cs=[(e,u) for e in range(3) for u in ([1] if p==2 else [1,2,4])]
 values=[{(p**e*u*i**3)%M for i in range(M)} for e,u in cs]
 # Zero is uninformative; nonzero x can still arise from a nonintegral root when
 # e=1 or 2? Its valuation must be at least e whenever nonnegative, hence integral.
 ok=set();ct=0
 for x,y,z in allpoints(p,M):
  ct+=1;fs={vals(q,x,y,z,M) for q in Q}; ok.update(c for c,vs in zip(cs,values) if fs<=vs)
 print(p,M,ct,sorted(ok))
