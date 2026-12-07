from itertools import product,combinations
from collections import Counter
import json
from pathlib import Path
import numpy as np
P=(1,0);M=(2,0);Q=(0,1);N=(0,2);pts=[(a,b,c)for a,b,c in product((1,2),repeat=3)]
from fractions import Fraction as F
from math import comb
for n,weights in [(12,{0:1,6:264,9:440,12:24}),(15,{0:1,6:40,9:410,12:270,15:8})]:
 for j in range(4):
  assert sum(comb(w,j)*v for w,v in weights.items())==729*comb(n,j)*F(2,3)**j
aff=list(product(range(3),repeat=2))
def linefree(P):
 return all(any((a[i]+b[i]+c[i])%3 for i in range(2))for a,b,c in combinations(P,3))
assert not any(map(linefree,combinations(aff,5)))
centered=[P for P in combinations(aff,4)if linefree(P)and not any(sum(v[j]for v in P)%3 for j in range(2))]
assert len(centered)==6 and all(all(tuple(-u%3 for u in v)in P for v in P)for P in centered)
for t,num in enumerate([16,8,8,10]):
 basis=np.array([(1,*v) for v in pts for i in range((t if v.count(1)%2 else 3-t) if v.count(1) else 6-t)])
 freq=Counter((basis @ np.array(list(product(range(3),repeat=4))).T %3!=0).sum(axis=0))
 assert freq[0]==1 and freq[15]==num
rays=[];columns=[]
for use in combinations([s for s in pts if s.count(1)%2==1],2):
 X=[]
 for s in pts:
  S=([P,M,Q,N]if s==(2,2,2)else ([(0,0)]if s.count(1)==2 else [P,M]if s in use else [Q,N]))
  X.extend([(1,*s,*u)for u in S])
 X=np.array(X);assert (X.T@X%3==0).all();weights=Counter(map(int,((np.array(list(product(range(3),repeat=6)))@X.T)%3!=0).sum(axis=1)));assert weights=={0:1,6:40,9:410,12:270,15:8},weights
 K=[]
 for q in combinations(range(15),4):
  if any((np.array([1,*ss])@X[list(q),:]%3==0).all()for ss in product((1,2),repeat=3)):K.append(q)
 print(use,'quadrangle incidence',Counter(v for q in K for v in q),'shape',K if not rays else '-')
 rays.append((use,K,[int(v)for v in X@3**np.arange(6)]))
Path('fifteen-arrays.json').write_text(json.dumps(rays,separators=(',',':'))+'\n')
