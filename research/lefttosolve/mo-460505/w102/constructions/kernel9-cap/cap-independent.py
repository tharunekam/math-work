from itertools import product,combinations
from collections import Counter
# Polynomial reduction independently via multiplication by a as (z,x+z,y).
V=list(product(range(3),repeat=3));zero=(0,0,0)
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def alpha(a):x,y,z=a;return z,(x+z)%3,y
def times(a,b):
 out=zero
 for x in b:
  for _ in range(x):out=add(out,a)
  a=alpha(a)
 return out
U=[x for x in V if x[2]==0]
# Generate orbits using actual action, not invariant labels.
pts=set(product(V,repeat=2));orbits=[];idx={}
while pts:
 h,u=min(pts);o={(add(add(h,times(w,u)),neg(times(w,w))),add(u,w)) for w in U}
 assert len(o)==9 and o<=pts
 for p in o:idx[p]=len(orbits)
 orbits.append(o);pts-=o
assert len(orbits)==81
# Affine translations of u, h compensated by a linear shear in h, plus h translations,
# normalize K and act transitively on the orbits. Therefore fix orbit 0.
# Enumerate affine lines once by sorted smallest point pair.
edges=set();points=sorted(idx)
for p,q in combinations(points,2):
 r=tuple(neg(add(x,y)) for x,y in zip(p,q))
 if r>q:edges.add(tuple(sorted({idx[p],idx[q],idx[r]})))
print('edges',dict(sorted(Counter(map(len,edges)).items())))
assert all(len(e)>=2 for e in edges)
pair=[set() for _ in orbits];triple={}
for e in edges:
 if len(e)==2:
  a,b=e;pair[a].add(b);pair[b].add(a)
 else:
  for a,b in combinations(e,2):triple.setdefault((a,b),set()).update(set(e)-{a,b})
best=[];nodes=0
def dfs(chosen,rest):
 global best,nodes
 nodes+=1
 if len(chosen)>len(best):best=chosen[:]
 while len(chosen)+len(rest)>len(best):
  a=rest.pop(0);forbidden=pair[a].copy()
  for b in chosen:forbidden.update(triple.get((b,a),()))
  dfs(chosen+[a],[b for b in rest if b not in forbidden])
dfs([0],[a for a in range(1,81) if a not in pair[0]])
assert len(best)==9
S=set().union(*(orbits[i] for i in best));assert len(S)==81
assert all(tuple(neg(add(x,y)) for x,y in zip(p,q)) not in S for p,q in combinations(S,2))
print('maximum',len(best),'nodes',nodes,'witness',best,'expanded points',len(S))
