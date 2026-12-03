"""Right-half orientation generating polynomial."""
from complex_root import *
from sympy import Poly,Symbol
from random import Random
def poly(n,m):
 T=Symbol('T');cs=[]
 for s in range(n):
  b=n-1-s;dp={0:1};mt=0
  for h,a in enumerate(reversed(m[1:]),1):
   nd={}
   for u,v in dp.items():
    for c in (0,1):
     v2=u+c
     if v2>s or s-v2>n-h:continue
     f=choose(b*h+n*v2-mt,a)
     if f:nd[v2]=nd.get(v2,0)+v*f
   dp=nd;mt+=a
  cs.append(sum(dp.values()))
 cs.append(chain_coefficient([n-1]*n,m))
 return Poly.from_list(cs[::-1],T)
def check(n,trials):
 rng=Random(518216)
 for i in range(trials):
  d=rng.randrange(n*(n-1)+1)
  c=sorted(rng.sample(range(d+n-2),n-2))
  m=(n*(n-1)-d,)+tuple(v-u-1 for u,v in zip([-1]+c,c+[d+n-2]))
  H=poly(n,m)
  if H:
   for sq,mul in H.sqf_list()[1]:
    if sq.count_roots()!=sq.degree():
     print('fail',n,m,H.all_coeffs(),flush=True);return
 print('pass',n,trials,flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):check(n,1000)
