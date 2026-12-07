import json
from itertools import permutations,product
from collections import Counter,defaultdict
from pathlib import Path
import numpy as np
D=json.loads(Path('complete-double-hosts.json').read_bytes())
shape=json.load(open('layouts.json'))[10]['positive_pairs']
E=[tuple(r[:2]) for r in shape];L=[tuple(i for i,B in enumerate(shape)if j in B)for j in range(5,13)]
group=[]
for p in permutations(range(5)):
 a=[E.index(tuple(sorted((p[i],p[j]))))for i,j in E]
 l=[tuple(sorted(a[i]for i in pair)) for pair in L]
 if set(l)!=set(L):continue
 group.append(list(p)+[5+L.index(x) for x in l])
def rref(A):
 R=A.copy()%3;r=0;P=[]
 for i in range(R.shape[1]):
  f=np.flatnonzero(R[r:,i])
  if not len(f):continue
  j=r+f[0];R[[j,r]]=R[[r,j]]
  R[r]=R[r]*R[r,i]%3
  for t in range(R.shape[0]):
   if t!=r:R[t]=(R[t]-R[t,i]*R[r])%3
  P.append(i);r+=1
  if r==R.shape[0]:break
 return P,R
sg=np.array([(1,*s)for s in product((1,2),repeat=6)],dtype=np.int16)
pw=(3**np.arange(7)).astype(np.int16)
def key(s):
 X=s['marks'];extra=sorted(set().union(*map(set,s['blocks']))-set(X))
 assert len(extra)==3
 A=np.array([[(v//3**j)%3 for v in X+extra]for j in range(7)],dtype=np.int16)
 best=None
 for perm in group:
  M=A[:,perm+list(range(13,20))];piv,_=rref(M[:,:13]);assert len(piv)==7
  _,T=rref(np.hstack([M[:,piv],np.eye(7,dtype=np.int16)]))
  Z=T[:,7:]@M%3
  V=sg[:,:,None]*Z[None,:,:]%3
  ps=np.minimum((pw[None,:,None]*V).sum(axis=1),(pw[None,:,None]*(-V%3)).sum(axis=1))
  for row in ps:
   k=tuple(row[:13])+tuple(sorted(row[13:17]))+tuple(sorted(row[17:]))
   if best is None or k<best:best=k
 return best
classes=defaultdict(list)
for i,s in enumerate(D):classes[key(s)].append(i)
print('group',len(group),'classes',len(classes),'sizes',Counter(map(len,classes.values())))
Path('physical-core-orbits.json').write_text(json.dumps(list(classes.values()))+'\n')
