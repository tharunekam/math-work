import sys,json
from itertools import combinations,product
from math import prod
from fractions import Fraction
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent/'prior'))
from rank6 import R,V
for f in ('triple_caps.json','pair20_caps.json'):
 for row in json.load(open(f)):
  s=frozenset(row['S']);i=int(row['m']==3);a=list(R[s]);assert a[i]==row['old'];a[i]=row['new'];R[s]=tuple(a)
from verify_mixed_pair_cert_min import J as mixed
for row in mixed['rows']:
 s=frozenset(row['S']);i=int(row['m']==3);a=list(R[s]);assert a[i]==row['old'];a[i]=row['new'];R[s]=tuple(a)
# Verified exact factorisations: final-pair-ecm/receipt.json at 739315e3.
for pair,m,old,new in [((7,13),3,3,2),((7,17),3,3,1),((13,17),1,4,2),((17,19),1,5,2),((13,23),1,6,5)]:
 ss=frozenset(pair);i=int(m==3);v=list(R[ss]);assert v[i]==old;v[i]=new;R[ss]=tuple(v)
TARGET={(0, (7, 11, 19, 23, 29, 31)), (0, (7, 13, 17, 19, 29, 31)), (0, (7, 11, 17, 19, 29, 31)), (1, (7, 13, 17, 19, 23, 31)), (1, (7, 11, 13, 17, 19, 29)), (1, (7, 13, 17, 19, 23, 29)), (1, (7, 11, 19, 23, 29, 31)), (1, (7, 11, 17, 19, 29, 31)), (1, (7, 11, 17, 23, 29, 31)), (1, (7, 13, 17, 19, 29, 31)), (0, (7, 11, 13, 17, 19, 29)), (0, (7, 13, 17, 19, 23, 29)), (0, (7, 13, 17, 19, 23, 31)), (0, (7, 11, 17, 23, 29, 31))}
C={}; opts={0:(0,),1:(1,),2:(2,),3:(1,2)}; K=22;records=[]
for line in open('orientation-counts.txt'):
 q,b,c,*counts=map(int,line.split());assert len(counts)==25 and sum(counts)>0
 assert not any(counts[5*i+j] for i,j in product(range(5),repeat=2) if i==4 or j==4)
 C[q,b,c]={(i,j) for i,j in product(range(4),repeat=2) if counts[5*i+j]}
def run():
 states=((np.arange(1<<15,dtype=np.int64)[None,:]>>np.arange(15,dtype=np.int64)[:,None])&1)
 J=json.load(open("next_level_batch5.json"));cases=0;rows=iter(J)
 for parity,E in enumerate(((1,0,1,0,1,1,1,0),(1,0,1,0,0,0,1,0))):

  for u in combinations(V,6):
   if (parity,u) not in TARGET:continue
   U=frozenset(u);P=[frozenset(t) for t in combinations(u,2)];H=[frozenset(t) for k in range(3,7) for t in combinations(u,k)]
   D2=[(i,j) for i,j in combinations(range(15),2) if not P[i]&P[j]]
   D3=[(i,j,k) for i,j,k in combinations(range(15),3) if len(P[i]|P[j]|P[k])==6]
   assert len(D2)==45 and len(D3)==15
   active=[q for q,e in zip(V,E) if e and q in U]
   r=np.array([R[s][0] for s in P],dtype=np.int64)[:,None];t=np.array([R[s][1] for s in P],dtype=np.int64)[:,None]
   ca=r+t*states;cb=r+t*(1-states)
   record=next(rows);assert record['parity']==parity and tuple(record['U'])==u
   T=sorted(active);table={tuple(r['loss']):r for r in record['rows']}
   for loss,row in table.items():
    cases+=1;A={q:q for q in u};B=A.copy()
    for q,k in zip(T,loss):
     if k:(A if k==1 else B)[q]-=1
    a={s:prod(A[q] for q in s) for s in R if s<=U};b={s:prod(B[q] for q in s) for s in R if s<=U};N=a[U]+b[U]
    assert N < 1<<50
    assert sum(sum(R[s])*(a[U]//a[s]) for s in P)<a[U]
    assert sum(sum(R[s])*(b[U]//b[s]) for s in P)<b[U]
    assert all(sum(R[s])<=min(a[s],b[s]) for s in P+H)
    base=np.zeros(states.shape[1],dtype=np.int64)
    for i,s in enumerate(P):base+=ca[i]*(a[U]//a[s])+cb[i]*(b[U]//b[s])
    for i,j in D2:base-=ca[i]*ca[j]*(a[U]//a[P[i]]//a[P[j]])+cb[i]*cb[j]*(b[U]//b[P[i]]//b[P[j]])
    for i,j,k in D3:base+=ca[i]*ca[j]*ca[k]+cb[i]*cb[j]*cb[k]
    # Every induced subfamily on <=4 vertices has sum of event probabilities <1.
    # Hence all complement polynomials positive and the full Shearer polynomial
    # is monotone decreasing in added events, even when it becomes negative.
    for c4 in combinations(u,4):
     W=frozenset(c4)
     for grid in (a,b):
      den=grid[W]
      assert sum(sum(R[s])*(den//grid[s]) for s in P+H if s<=W)<den
    high={}
    for s in H:
     x,y=R[s];p=a[U]//a[s];q=b[U]//b[s]
     pa=np.full(base.shape,p,dtype=np.int64);qb=np.full(base.shape,q,dtype=np.int64)
     for i,t in enumerate(P):
      if not s&t:pa-=ca[i]*(p//a[t]);qb-=cb[i]*(q//b[t])
     assert pa.min()>0 and qb.min()>0
     high[s]=(x*pa+(x+y)*qb,(x+y)*pa+x*qb)
    # Complementary triples have a positive product in the independence
    # polynomial. Optimize the two-event block exactly, including all 4
    # possible allocations, and combine disjoint blocks by max-plus DP.
    dp=np.array([base])
    for s in H:
     h=high[s];one=np.maximum(*h)
     if len(s)==3:
      t=U-s
      if tuple(sorted(s))>tuple(sorted(t)):continue
      k=high[t];one=np.maximum(one,np.maximum(*k))
      x,y=R[s];z,w=R[t]
      both=np.maximum.reduce([h[i]+k[j]-((x+(y if i else 0))*(z+(w if j else 0))+(x+(0 if i else y))*(z+(0 if j else w))) for i,j in product(range(2),repeat=2)])
      n=len(dp);v=np.full((n+2,len(base)),-(1<<60),dtype=np.int64)
      v[:n]=dp;v[1:n+1]=np.maximum(v[1:n+1],dp+one);v[2:]=np.maximum(v[2:],dp+both)
     else:
      n=len(dp);v=np.full((n+1,len(base)),-(1<<60),dtype=np.int64)
      v[:n]=dp;v[1:]=np.maximum(v[1:],dp+one)
     dp=v[:K+1]
    assert len(dp)==K+1
    maxes=dp.max(axis=1)
    assert N==row['N'] and [N-int(x) for x in maxes]==row['survive'],(parity,u,loss)
   # Check every original scenario, not just the reduced antichain. If an
   # available pattern was omitted, ignore it; retained choices must suffice.
   lower=[Fraction(1)]*(K+1)
   for b,c in ([(0,3)] if parity==0 else [(1,4),(2,5)]):
    for ts in product(*(C[q,b,c] for q in T)):
     available=[r for r in table if any(all(k in opts[t[i]] for k,t in zip(r,ts)) for i in (0,1))]
     assert available,(parity,u,ts)
     lower=[min(x,max(Fraction(table[r]['survive'][k],table[r]['N']) for r in available)) for k,x in enumerate(lower)]
   assert list(map(str,lower))==record['minima'],(parity,u)
   print('verified',parity,u,len(table),flush=True)
 assert next(rows,None) is None
 print('Expanded DP and all original scenarios independently verified:',cases,'rows',cases*(1<<15),'endpoints')

run()
