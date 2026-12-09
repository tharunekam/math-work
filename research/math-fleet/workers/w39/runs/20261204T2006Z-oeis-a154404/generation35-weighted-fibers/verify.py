"""Exact replay. Floating point is not used in the mathematical tests."""
from inventory import F,f,certify,proved,excluded
from math import gcd,isqrt,prod
from collections import Counter,defaultdict
from fractions import Fraction as Q
from sympy import factorint,divisors
import numpy as np,json
N=100000; scale=1<<30
phi=np.arange(N+1,dtype=np.int64)
for p in range(2,N+1):
 if phi[p]==p:phi[p::p]-=phi[p::p]//p
P=np.array([p for p in range(182,N+1,2) if p not in excluded],dtype=np.int64)
cert=json.load(open('certificate.json'));ms=sorted({m for case in cert for _,_,ws in case['leaves'] for m,a,w in ws});support={}
for m in ms:
 fac={int(p):int(e) for p,e in factorint(f[m]).items()};assert prod(p**e for p,e in fac.items())==f[m]
 for p in fac:certify(p)
 support[m]=set(fac)-{2}
from functools import lru_cache
@lru_cache(None)
def counts(p,m,d,a):
 v=F[p];l=len(v);g=gcd(l,d);u=int(phi[l]//phi[g]);c=Counter(v[m*x%l] for x in range(l) if gcd(x,l)==1 and x%g==a%g)
 assert sum(c.values())==u and c[0]==(u if p in support[m] else 0)
 return c,u
res=[]
for case in cert:
 H=case['anchors'];k=case['k'];parity=case['parity'];leaves=case['leaves'];assert len(set(H))==len(H) and set(H)<=F.keys() and k>=len(H)
 assert sorted(mask for mask,d,ws in leaves)==list(range(1<<len(H)))
 bounds=[]
 for mask,d,ws in leaves:
  D={p for j,p in enumerate(H) if mask>>j&1};W=sum(w for m,a,w in ws);assert W>0 and W*scale*max(1,d)<2**62
  assert all(0<m<len(f) and w>0 and int(m%3==0)==parity and 0<=a<d and gcd(a,d)==1 for m,a,w in ws)
  assert len({(m,a) for m,a,w in ws})==len(ws)
  charge=Q(sum(w*len(support[m]-D) for m,a,w in ws),W)
  # A[m,g] is the largest aggregated integer mass over one unit class modulo g.
  masses=defaultdict(list)
  for m,a,w in ws:masses[m].append((a,w))
  tail=np.zeros(len(P),dtype=np.int64);infinite=0
  for m,aw in masses.items():
   q=P//np.gcd(P,m);g=np.gcd(q,d);c=np.where((m%2==1)|(q%4==0),2,1)
   # c*phi(g)/phi(q) bounds the maximum probability per unit point times collision count.
   for gg in map(int,divisors(d)):
    z=Counter()
    for a,w in aw:z[a%gg]+=w
    A=max(z.values());v=(scale*c*phi[gg]+phi[q]-1)//phi[q]
    tail+=np.where(g==gg,A*v,0)
   A=max(w for a,w in aw);den=max(1,isqrt(N//(2*m)));infinite+=A*((2*scale*int(phi[d])+den-1)//den)
  B=Q(max(int(tail.max()),infinite),W*scale)
  values={}
  for p in F:
   c=defaultdict(Q)
   for m,a,w in ws:
    h,u=counts(p,m,d,a)
    for r,n in h.items():
     if r:c[r]+=Q(w*n,W*u)
   vp=max(c.values(),default=Q(0));values[p]=vp if p in D else vp-Q(sum(w for m,a,w in ws if p in support[m]),W)
  upper=charge+sum(values[p] for p in D)+sum(sorted([values[p] for p in values if p not in H]+[B]*k+[Q(0)]*k,reverse=True)[:k-len(D)])
  assert upper<3,(parity,mask,upper)
  bounds.append([mask,d,str(B),str(upper)])
 worst=max(bounds,key=lambda row:Q(row[3]));res.append(dict(parity=parity,k=k,leaves=len(bounds),worst=worst,worst_decimal=float(Q(worst[3])),bounds=bounds))
print(json.dumps(dict(inventory=len(F),lucas_primes=len(proved),multipliers=ms,tail_profiles=len(P)+1,results=res),indent=2))
