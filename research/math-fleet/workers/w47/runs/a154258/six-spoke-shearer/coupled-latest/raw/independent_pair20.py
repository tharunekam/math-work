import pair20_refine
"""Independent exact recurrence and sorted marginal verification.
No use of the primary max-plus DP, nor its pair matching expansion.
"""
from rank_triples import V,R,combinations,prod,Fraction,product
import numpy as np,json
from hashlib import sha256
# Independently reconstruct all exact primitive Lucas quotients via F doubling.
def fib(n):
 if not n:return (0,1)
 a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
 return (d,c+d) if n%2 else (c,d)
def quotient(S,m):
 numer=denom=1
 for k in range(len(S)+1):
  for T in combinations(S,k):
   a,b=fib(m*prod(T));L=2*b-a
   if (len(S)-k)%2:denom*=L
   else:numer*=L
 z,r=divmod(numer,denom);assert r==0;return z
reconstructed={}
for row in json.load(open('triple_caps.json')):
 S=tuple(row['S']);m=row['m'];z=quotient(S,m)
 if m==3:z,r=divmod(z,quotient(S,1));assert r==0
 assert sha256(z.to_bytes((z.bit_length()+7)//8,'big')).hexdigest()==row['quotient_sha256']
 hits=[p for p in row['screen_hits'] if z%p==0];assert hits==row['quotient_hits']
 tail=row['tail'];assert all(p<tail for p in hits)
 z0=z//prod(hits);lo,hi=0,z.bit_length()+1
 while hi-lo>1:
  mid=(lo+hi)//2
  if tail**mid<=z0:lo=mid
  else:hi=mid
 assert lo==row['tail_count'] and row['new']==min(row['old'],len(hits)+lo)
 key=(frozenset(S),m)
 if key in reconstructed:assert row['old']==reconstructed[key]
 reconstructed[key]=row['new']
for (s,m),cap in reconstructed.items():assert R[s][m==3]==cap
J=json.load(open('complement17_receipt.json'));rows=iter(J['rows']);minima=[[Fraction(1)]*18 for _ in range(2)];bad=[[set() for _ in range(18)] for _ in range(2)];cases=0
for parity,E in enumerate(((1,0,1,0,1,1,1,0),(1,0,1,0,0,0,1,0))):
 for u in combinations(V,6):
  active=[q for q,e in zip(V,E) if e and q in u];U=63;ss=list(range(1,64));P=[s for s in ss if s.bit_count()==2];H=[s for s in ss if s.bit_count()>=3]
  R0={s:R[frozenset(q for i,q in enumerate(u) if s>>i&1)] for s in P+H};S=np.arange(1<<15,dtype=np.int64);ca={};cb={}
  for i,s in enumerate(P):
   r,t=R0[s];d=(S>>(14-i))&1;ca[s]=r+t*d;cb[s]=r+t*(1-d)
  for mask in range(1<<len(active)):
   A=dict(zip(u,u));B=A.copy()
   for i,q in enumerate(active):(A if mask>>i&1 else B)[q]-=1
   grids=[];polys=[]
   for G,C in [(A,ca),(B,cb)]:
    g=[prod(G[q] for i,q in enumerate(u) if s>>i&1) for s in range(64)];Q=[1]
    for W in ss:
     l=W&-W;z=Q[W^l]*g[l]
     for p in P:
      if p&l and p&W==p:z=z-C[p]*Q[W^p]
     Q.append(z)
    for W in ss:
     if W.bit_count()<=4:
      assert sum(sum(R0[h])*(g[W]//g[h]) for h in P+H if h&W==h)<g[W]
    grids.append(g);polys.append(Q)
   ga,gb=grids;qa,qb=polys;N=ga[U]+gb[U];base=qa[U]+qb[U]
   gains={}
   for h in H:
    r,t=R0[h];a=qa[U^h];b=qb[U^h]
    gains[h]=(r*(a+b)+t*b+np.zeros_like(base),r*(a+b)+t*a+np.zeros_like(base))
   marg=[]
   for h in H:
    if h.bit_count()==3:
     k=U^h
     if h>k:continue
     one=np.maximum.reduce((*gains[h],*gains[k]));r,t=R0[h];v,w=R0[k]
     two=np.maximum.reduce([gains[h][i]+gains[k][j]-(r+i*t)*(v+j*w)-(r+(1-i)*t)*(v+(1-j)*w) for i,j in product(range(2),repeat=2)])
     assert np.all(two<=2*one)
     assert np.all(two>=one)
     marg.extend([one,two-one])
    else:marg.append(np.maximum(*gains[h]))
   assert len(marg)==42
   top=np.sort(np.array(marg),axis=0)[::-1][:17]
   survive=[int(base.min()),*map(int,(base[None,:]-np.cumsum(top,axis=0)).min(axis=1))]
   row=next(rows);assert (row['parity'],tuple(row['U']),row['mask'],row['N'])==(parity,u,mask,N)
   assert survive==[N-x for x in row['maximum_costs']],(parity,u,mask,survive)
   for k,x in enumerate(survive):
    minima[parity][k]=min(minima[parity][k],Fraction(x,N))
    if x<=0:bad[parity][k].add(u)
   cases+=1
assert next(rows,None) is None and cases==562
for p in (0,1):
 for k in range(14,18):print('parity',p,'k',k,'minimum',minima[p][k],'bad tuples',len(bad[p][k]),sorted(bad[p][k]))
assert all(minima[p][15]>0 for p in (0,1))
print('independent exact quotient checks 152; independent recurrence/marginal cases',cases,'endpoints',cases*(1<<15),'verified')
