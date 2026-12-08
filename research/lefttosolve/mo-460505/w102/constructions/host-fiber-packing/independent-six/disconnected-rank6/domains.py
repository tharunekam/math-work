from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
# coordinates in F3^6; a seventh coordinate is handled separately.
N=729
V=np.array([[(i//3**j)%3 for j in range(6)] for i in range(N)],dtype=np.int16)
P=3**np.arange(6,dtype=np.int16)
add=((V[:,None,:]+V[None,:,:])%3)@P
neg=(-V%3)@P
A=[3**j for j in range(6)]
D={e:set(int(add[a,b]) for a in (A[e[0]],neg[A[e[0]]]) for b in (A[e[1]],neg[A[e[1]]])) for e in combinations(range(6),2)}
def match(v):
 if not v: yield ();return
 a,*w=v
 for b in w:
  for m in match([x for x in w if x!=b]):yield tuple(sorted(((a,b),)+m))
M=list(match(list(range(6))))
perms=[tuple(M.index(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in m))) for m in M) for p in permutations(range(6))]
sets=set(combinations(range(15),7)); reps=[]
while sets:
 s=min(sets); orbit={tuple(sorted(p[i] for i in s)) for p in perms};sets-=orbit
 c=Counter(e for i in s for e in M[i]);
 if max(c.values())<=2:reps.append((s,len(orbit)))
print('reps',len(reps),'labelled',sum(n for _,n in reps),flush=True)
# Use oriented tree representatives r_i=r+delta_i. Every non-tree constraint
# allows either difference in D or sum in D. In the latter case 2r+delta_i+delta_j in D.
def assignments(S):
 labels=sorted(set(e for i in S for e in M[i]));owners={e:[i for i in S if e in M[i]] for e in labels}
 edges=[(ij[0],ij[1],e) for e,ij in owners.items() if len(ij)==2]
 tree=[];seen={S[0]}
 while len(seen)<len(S):
  for a,b,e in edges:
   if (a in seen)!=(b in seen):
    if b in seen:a,b=b,a
    tree.append((a,b,e));seen.add(b);break
  else:raise AssertionError('disconnected')
 for ds in product(*(sorted(D[e]) for a,b,e in tree)):
  R={S[0]:0}
  for (a,b,e),d in zip(tree,ds):R[b]=int(add[R[a],d])
  roots=None
  for a,b,e in edges:
   if int(add[R[a],neg[R[b]]]) in D[e]:continue
   # 2r = d-delta_a-delta_b, so r=-(d-delta_a-delta_b)
   s=int(add[R[a],R[b]]);possible={int(add[s,neg[d]]) for d in D[e]}
   roots=possible if roots is None else roots&possible
   if not roots:break
  if roots is None or roots:yield R,roots,owners

def components(S):
 left=set(S)
 while left:
  group={min(left)}
  while True:
   nxt=group|{i for i in left if any(set(M[i])&set(M[j]) for j in group)}
   if nxt==group:break
   group=nxt
  left-=group;yield tuple(sorted(group))
# Independent physical checks using signed-coordinate symmetry and literal point sets.
N7=2187
W=np.array([[(i//3**j)%3 for j in range(7)] for i in range(N7)],dtype=np.int16)
Q=3**np.arange(7,dtype=np.int16)
plus=((W[:,None,:]+W[None,:,:])%3)@Q
minus=(-W%3)@Q
canon=np.minimum(np.arange(N7),minus)
from functools import lru_cache
@lru_cache(None)
def plane(a,b,c):
 return frozenset(int(canon[plus[plus[x,y],z]]) for x in (0,a,minus[a]) for y in (0,b,minus[b]) for z in (0,c,minus[c]))-{0}
def sec(a,b):return (int(canon[plus[a,b]]),int(canon[plus[a,minus[b]]]))
