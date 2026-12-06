from rank15 import V,R,combinations,prod,Fraction
import numpy as np,json
J=json.load(open('full_shearer_relax_receipt.json'))
rows=iter(J['rows']); minimum=[Fraction(1),Fraction(1)];min14=[Fraction(1),Fraction(1)];bad=[set(),set()];cases=0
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
     l=W&-W
     z=Q[W^l]*g[l]
     for p in P:
      if p&l and p&W==p:z=z-C[p]*Q[W^p]
     Q.append(z)
    grids.append(g);polys.append(Q)
   ga,gb=grids;qa,qb=polys;N=ga[U]+gb[U];base=qa[U]+qb[U]
   high=[]
   for h in H:
    r,t=R0[h];a=qa[U^h];b=qb[U^h];high.append(r*(a+b)+t*np.maximum(a,b)+np.zeros_like(base))
   row=next(rows);survive=[]
   for k in (14,15):
    top=np.partition(np.array(high),len(H)-k,axis=0)[-k:,:].sum(axis=0);survive.append(int((base-top).min()))
   assert (row['parity'],tuple(row['U']),row['mask'],row['N'])==(parity,u,mask,N)
   assert survive==[N-row['maximum_costs'][k] for k in (14,15)],(u,mask,survive)
   assert survive[0]>0;min14[parity]=min(min14[parity],Fraction(survive[0],N));minimum[parity]=min(minimum[parity],Fraction(survive[1],N));cases+=1
   if survive[1]<=0:bad[parity].add(u)
assert next(rows,None) is None
print('independent recurrence cases',cases,'endpoints',cases*(1<<15),'min14',*[str(m) for m in min14],'min15',*[str(m) for m in minimum],'bad tuples',*[sorted(b) for b in bad]);assert cases==562

assert len(bad[0])==7 and not bad[1]
