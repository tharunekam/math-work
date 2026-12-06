from itertools import combinations, permutations
from math import comb
from hashlib import sha256
import json, sys
import numpy as np
from scipy.sparse import csr_matrix, hstack
from scipy.optimize import linprog
H=range(9); L=range(9,12); V=range(12)
T=list(combinations(V,3)); P=list(combinations(H,2)); TS=list(map(set,T)); N=len(T)
# Every graph with at most four edges has <=8 nonisolated vertices.
G=[ [()], [((0,1),)], [((0,1),(0,2)),((0,1),(2,3))],
 [((0,1),(0,2),(1,2)),((0,1),(0,2),(0,3)),((0,1),(1,2),(2,3)),((0,1),(1,2),(3,4)),((0,1),(2,3),(4,5))],
 [((0,1),(1,2),(2,3),(0,3)),((0,1),(0,2),(1,2),(0,3)),((0,1),(0,2),(0,3),(0,4)),((0,1),(0,2),(0,3),(3,4)),((0,1),(1,2),(2,3),(3,4)),((0,1),(0,2),(1,2),(3,4)),((0,1),(0,2),(0,3),(4,5)),((0,1),(1,2),(2,3),(4,5)),((0,1),(1,2),(3,4),(4,5)),((0,1),(1,2),(3,4),(5,6)),((0,1),(2,3),(4,5),(6,7))] ]
for q,gs in enumerate(G):
 seen=set()
 for g in gs:
  n=max((v for e in g for v in e),default=-1)+1
  orb={tuple(sorted(tuple(sorted((p[u],p[v]))) for u,v in g)) for p in permutations(range(8),n)}
  assert not seen.intersection(orb);seen.update(orb)
 assert len(seen)==comb(28,q)
 print('graph orbit coverage',q,len(gs),len(seen),flush=True)
A=[]; b=[]
def add(row,rhs):A.append(row);b.append(rhs)
def eq(row,rhs):add(row,rhs);add([-x for x in row],-rhs)
for s in combinations(V,5):add([-int(t<=set(s)) for t in TS],-1)
for p in P:add([-int(set(p)<=t) for t in TS],-2)
for v in V:eq([int(v in t) for t in TS],10 if v<9 else 9)
for l in L:
 for n,k in [(5,3),(6,6),(7,12),(8,20),(9,30)]:
  for s in combinations(H,n):
   add([-int(t<=set(s))-k*int(l in t and len(t&set(s))==2) for t in TS],-k)
baseA=A[:];baseb=b[:]
certs=[]
for z in (0,1):
 for c in range(9-3*z,(27-3*z)//2+1):
  for q in range((27-2*c-3*z)//3+1):
   for gi,g in enumerate(G[q]):
    key=f"{z}-{c}-{q}-{gi}"
    if len(sys.argv)>1 and not key.startswith(sys.argv[1]):continue
    A=baseA[:];b=baseb[:];eq([int(sum(v>=9 for v in t)==2) for t in T],c)
    for l in (10,11):add([-int(l in t and sum(v<9 for v in t)==2) for t in T],-q)
    # Rounded deletion for every induced subset of the fixed link graph.
    masks=[sum(1<<v for v in e) for e in g]; f={}
    for n in range(4,10):
     for s in combinations(H,n):
      m=sum(1<<v for v in s)
      f[m]=int(not any(m&e==e for e in masks)) if n==4 else (sum(f[m^(1<<v)] for v in s)+n-4)//(n-3)
      if n>=5 and f[m]:add([-int(t<=set(s)) for t in TS],-f[m])
    AA=np.array(A,dtype=np.int64);bb=np.array(b,dtype=np.int64); sp=csr_matrix(AA); elast=hstack([sp,-np.ones((len(b),1))],format='csr')
    lo=np.zeros(N,dtype=np.int64);hi=np.ones(N,dtype=np.int64)
    for t in T:
     if t==(9,10,11):lo[T.index(t)]=hi[T.index(t)]=z
     elif t[-1]==9 and t[1]<9:lo[T.index(t)]=hi[T.index(t)]=int(t[:2] in g)
    # Trace consists of branch variable or sparse nonnegative integer dual.
    trace=[]; count=[0,0]; maxdepth=[0]
    def visit(depth):
     count[0]+=1;maxdepth[0]=max(maxdepth[0],depth)
     if count[0]>2000:raise RuntimeError('node budget')
     res=linprog(np.r_[np.zeros(N),1.],A_ub=elast,b_ub=bb,bounds=list(zip(lo,hi))+[(0,None)],method='highs')
     assert res.status==0,res.message
     y=np.maximum(-res.ineqlin.marginals,0)
     if res.x[-1]>1e-8:
      for scale in (10000,1000000,100000000):
       w=np.rint(scale*y).astype(np.int64); ix=np.flatnonzero(w)
       # Verify using bounded integer arithmetic, independent of LP tolerances.
       assert sum(int(w[i]) for i in ix)*10000 < 2**63
       a=w[ix]@AA[ix]; lhs=int(a@np.where(a>=0,lo,hi));rhs=int(w[ix]@bb[ix])
       if lhs>rhs:
        trace.append(['d',[[int(i),int(w[i])] for i in ix]]);count[1]+=1;return
      raise RuntimeError('no exact dual')
     x=res.x[:N]; frac=np.minimum(x,1-x); priority=np.array([2 if sum(v>=9 for v in t)==2 else 1.5 if t[-1]>=9 else 1 for t in T]); j=int(np.argmax(frac*priority))
     if frac[j]<1e-7:raise RuntimeError('integer candidate '+str(x))
     assert lo[j]==0 and hi[j]==1
     trace.append(['b',j]);hi[j]=0;visit(depth+1);hi[j]=1;lo[j]=1;visit(depth+1);lo[j]=0
    try:visit(0)
    except RuntimeError as e:
     print('unresolved',z,c,q,gi,str(e)[:120],flush=True);continue
    # Independently replay the tree: all leaves have an exact box lower bound > rhs.
    it=iter(trace)
    def replay():
     typ,data=next(it)
     if typ=='b':
      j=data;assert 0<=j<N and lo[j]==0 and hi[j]==1
      hi[j]=0;replay();hi[j]=1;lo[j]=1;replay();lo[j]=0
     else:
      assert typ=='d' and all(0<=i<len(b) and w>=0 for i,w in data)
      ix=np.array([i for i,w in data]); w=np.array([w for i,w in data],dtype=np.int64)
      assert sum(map(int,w))*10000 < 2**63
      a=w@AA[ix];assert int(a@np.where(a>=0,lo,hi))>int(w@bb[ix])
    replay();assert next(it,None) is None
    certs.append([z,c,q,gi,trace]);print('case',z,c,q,gi,'nodes',count[0],'leaves',count[1],'depth',maxdepth[0],flush=True)

data=(json.dumps(certs,separators=(',',':'))+'\n').encode()
open('w67_low_certificate_'+(sys.argv[1] if len(sys.argv)>1 else 'all')+'.json','wb').write(data)
print('certified cases',len(certs),'nodes',sum(len(x[-1]) for x in certs),'certificate sha256',sha256(data).hexdigest(),flush=True)
