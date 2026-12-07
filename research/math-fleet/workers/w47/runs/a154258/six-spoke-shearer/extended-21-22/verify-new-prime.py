from collections import Counter
from math import isqrt
from pathlib import Path
import json,numpy as np,hashlib
p=329449778569;S=(23,29);D=S[0]*S[1];m=3
assert all(p%d for d in range(2,isqrt(p)+1));F=[0,1]
for _ in range(6*D):F.append((F[-2]+F[-1])%p)
assert F[6*D:6*D+2]==[0,1]
for q in (2,3,*S):assert F[6*D//q:6*D//q+2]!=[0,1]
A=F[2:6*D:6];B=F[4:6*D:6]
def count1(T):
 x=Counter((a+t)%p for a in A for t in T);y=Counter((b+t)%p for b in B for t in T)
 return [max(x.values()),max(y.values()),max((x+y).values())]
def count2(T):
 def hist(v):return int(np.unique(v,return_counts=True)[1].max())
 t=np.asarray(T,dtype=np.int64);a=((np.asarray(A,dtype=np.int64)[:,None]+t)%p).ravel();b=((np.asarray(B,dtype=np.int64)[:,None]+t)%p).ravel()
 return [hist(a),hist(b),hist(np.concatenate([a,b]))]
whole=[];part={str(q):[] for q in S};cells=0
for b in range(6):
 T=[(t,F[t]**2%p) for t in range(b,6*D,6)];V=[v for _,v in T]
 x=count1(V);assert x==count2(V);whole.append(x);cells+=2*D*len(V)
 for q in S:
  groups=[[] for _ in range(D//q)]
  for t,v in T:groups[t%(D//q)].append(v)
  assert all(len(g)==q for g in groups)
  X=[]
  for g in groups:
   v=count1(g);assert v==count2(g);X.append(v);cells+=2*D*len(g)
  part[str(q)].append(list(map(max,zip(*X))))
raw=(json.dumps([dict(S=S,rows=[[p,m,whole,part]])],sort_keys=True,separators=(',',':'))+'\n').encode()
assert hashlib.sha256(raw).hexdigest()=='48eaf046dc413b45d2f4e4ea854c428cde6c1add2d1b72bdd1d8bc05ae76d970'
assert raw==Path('new-prime-incidence.json').read_bytes() and cells==16016004
print('PASS',cells,'visits per method')
