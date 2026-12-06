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
def cases(u,p):
 T=sorted(set(u)&({7,13,19,23,29} if p==0 else {7,13,29}));out=set()
 for b,c in ([(0,3)] if p==0 else [(1,4),(2,5)]):
  for scenario in product(*(sorted(C[q,b,c]) for q in T)):
   a=set()
   for i in (0,1):a.update(product(*(opts[t[i]] for t in scenario)))
   out.add(tuple(sorted(a)))
 minimal=[]
 for a in sorted(out,key=lambda x:(len(x),x)):
  s=set(a)
  if not any(t<=s for t in minimal):minimal.append(s)
 return T,minimal
for parity,E in enumerate(((1,0,1,0,1,1,1,0),(1,0,1,0,0,0,1,0))):
 for u in combinations(V,6):
  if (parity,u) not in TARGET:continue
  active=[q for q,e in zip(V,E) if e and q in u];U=63;ss=list(range(1,64));P=[s for s in ss if s.bit_count()==2];H=[s for s in ss if s.bit_count()>=3]
  R0={s:R[frozenset(q for i,q in enumerate(u) if s>>i&1)] for s in P+H};S=np.arange(1<<15,dtype=np.int64);ca={};cb={}
  for i,s in enumerate(P):
   r,t=R0[s];d=(S>>(14-i))&1;ca[s]=r+t*d;cb[s]=r+t*(1-d)
  T,scenarios=cases(u,parity); table={}
  for loss in sorted(set().union(*scenarios)):
   A=dict(zip(u,u));B=A.copy()
   for q,k in zip(T,loss):
    if k:(A if k==1 else B)[q]-=1
   grids=[];polys=[]
   for G,C0 in [(A,ca),(B,cb)]:
    g=[prod(G[q] for i,q in enumerate(u) if s>>i&1) for s in range(64)];Q=[1]
    for W in ss:
     l=W&-W;z=Q[W^l]*g[l]
     for p in P:
      if p&l and p&W==p:z=z-C0[p]*Q[W^p]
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
   top=np.sort(np.array(marg),axis=0)[::-1][:K]
   survive=[int(base.min()),*map(int,(base[None,:]-np.cumsum(top,axis=0)).min(axis=1))]
   table[loss]=(N,survive)
  local=[min(max(Fraction(table[x][1][k],table[x][0]) for x in scenario) for scenario in scenarios) for k in range(K+1)]
  records.append(dict(parity=parity,U=u,scenarios=len(scenarios),minima=list(map(str,local)),rows=[dict(loss=x,N=n,survive=v) for x,(n,v) in table.items()]))
  print(parity,u,len(scenarios),len(table),list(map(str,local[16:20])),flush=True)
for p in (0,1):
 rr=[r for r in records if r['parity']==p]; print('SUMMARY',p,sum(r['scenarios'] for r in rr),sum(len(r['rows']) for r in rr),[(k,str(min(Fraction(r['minima'][k]) for r in rr)),sum(Fraction(r['minima'][k])>0 for r in rr)) for k in range(16,K+1)],flush=True)
Path('next_level_batch5.json').write_text(json.dumps(records,sort_keys=True,separators=(',',':'))+'\n')
