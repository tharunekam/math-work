"""Independent coordinate recurrence and complementary block marginal selection; integer counts."""
from rank_new import V,R,combinations,prod,Fraction
import numpy as np,json,sys
for parity,E in enumerate(((1,0,1,0,1,1,1,0),(1,0,1,0,0,0,1,0))):
 if len(sys.argv)>1 and parity!=int(sys.argv[1]):continue
 J=json.load(open('pair_refined_exact_receipt_'+str(parity)+'.json'));tuples=list(combinations(V,6));lo=int(sys.argv[2]) if len(sys.argv)>2 else 0;hi=int(sys.argv[3]) if len(sys.argv)>3 else len(tuples);chosen=set(tuples[lo:hi]);rows=iter(r for r in J['rows'] if tuple(r['U']) in chosen);minima=[Fraction(1)]*4;bad=[set() for _ in minima];cases=0
 for u in tuples[lo:hi]:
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
    grids.append(g);polys.append(Q)
   ga,gb=grids;qa,qb=polys;N=ga[U]+gb[U];base=qa[U]+qb[U]
   assert N<1<<50
   for g in grids:
    for W in ss:
     if W.bit_count()==4:assert sum(sum(R0[h])*(g[W]//g[h]) for h in R0 if h&W==h)<g[W]
   marg=[];blocks=[]
   for h in H:
    r,t=R0[h];a=qa[U^h];b=qb[U^h];assert np.min(a)>0 and np.min(b)>0
    # Cost when the phase-A allocation is x=0 or x=t.
    if h.bit_count()!=3:blocks.append([r*(a+b)+t*np.maximum(a,b)+np.zeros_like(base)]);continue
    k=U^h
    if h>k:continue
    s,v=R0[k];c=qa[h];d=qb[h]
    one=np.maximum(r*(a+b)+t*np.maximum(a,b),s*(c+d)+v*np.maximum(c,d))
    # Full cost is affine separately in x,y, so four endpoint values suffice.
    vals=[]
    for x in (0,t):
     for y in (0,v):
      vals.append((r+x)*(a-s-y)+(r+t-x)*(b-s-v+y)+(s+y)*c+(s+v-y)*d)
    two=np.maximum.reduce(vals);assert np.all(two>=one) and np.all(two<=2*one)
    blocks.append([one,two-one])
   # Independently take the top k marginal costs without sorting; ties can
   # always be resolved so that first marginal precedes the second of its block.
   marg=np.stack([m for block in blocks for m in block]);assert marg.shape==(42,1<<15)
   row=next(rows);assert (row['parity'],tuple(row['U']),row['mask'],row['N'])==(parity,u,mask,N)
   part=np.partition(marg,(24,25,26,27),axis=0)
   for i,k in enumerate((15,16,17,18)):
    cost=part[-k:,:].sum(axis=0);survive=int((base-cost).min())
    assert survive==N-row['maximum_costs'][k],(u,mask,k,survive)
    minima[i]=min(minima[i],Fraction(survive,N))
    if survive<=0:bad[i].add(u)
   cases+=1
 assert next(rows,None) is None
 print('independent parity',parity,'tuple interval',lo,hi,'cases',cases,'endpoints',cases*(1<<15),'minima k15..18',*[str(m) for m in minima],'unresolved counts',*[len(b) for b in bad],'unresolved k17',sorted(bad[2]),flush=True)
