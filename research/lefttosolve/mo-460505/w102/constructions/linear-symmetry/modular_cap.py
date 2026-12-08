from itertools import product, combinations
from collections import Counter
import numpy as np
# F3[x]/(x^7). T: multiply by 1+x. g: multiply f, substitute x+x^3+x^4.
n=7
I=(1,0,0,0,0,0,0); sig=(0,1,0,1,1,0,0)
def add(a,b):return tuple((i+j)%3 for i,j in zip(a,b))
def mul(a,b):return tuple(sum(a[j]*b[i-j] for j in range(i+1))%3 for i in range(n))
def sub(a):
 out=(0,)*n
 for c in a[::-1]:out=add(mul(out,sig),(c,0,0,0,0,0,0))
 return out
# 729 normalized exterior points. id encodes coefficients x^1 through x^6.
vectors=np.array(list(product(range(3),repeat=6)),dtype=np.int16)
weights=3**np.arange(5,-1,-1)
third=((-vectors[:,None,:]-vectors[None,:,:])%3)@weights
T=tuple([1,1,0,0,0,0,0]);
chart=[(1,)+tuple(map(int,v)) for v in vectors]
idx={v:i for i,v in enumerate(chart)}
tmap=[idx[mul(T,v)] for v in chart]
subs=[sub(v) for v in chart]
# H shorts: invariant quadrangles in 13 projective directions.
H=[v for v in product(range(3),repeat=3) if any(v) and next(z for z in v if z)==1]
def norm(v):return tuple(z*next(z for z in v if z)%3 for z in v)
def ht(v):return norm((v[0],(v[0]+v[1])%3,(v[1]+v[2])%3))
def cap4(s):return not any(norm(tuple((u[i]+a*v[i])%3 for i in range(3))) in s for u,v in combinations(s,2) for a in [1,2])
quads=[s for s in combinations(H,4) if set(map(ht,s))==set(s) and cap4(s)]
print('H invariant quadrangles',len(quads),quads,flush=True)
# All order-three g with restriction on H in <T|H>, as required by local stabilizer.
fs=[]
for cs in product(range(3),repeat=6):
 f=(1,)+cs
 if mul(mul(f,sub(f)),sub(sub(f)))!=I:continue
 j=cs[0]
 if (cs[1]+1)%3!=(j*(j-1)//2)%3:continue
 fs.append(f)
print('generators',len(fs),Counter(f[1] for f in fs),flush=True)
# Dedup via actual orbit partitions (sufficient for cap testing), not isomorphism.
seen=set(); hist=Counter(); solutions=[]
for f in fs:
 gmap=[idx[mul(f,v)] for v in subs]
 rem=set(range(729)); orbs=[]
 while rem:
  v=min(rem); s={v}; q=[v]
  for w in q:
   for p in (tmap[w],gmap[w]):
    if p not in s:s.add(p);q.append(p)
  rem.difference_update(s);orbs.append(tuple(sorted(s)))
 key=tuple(orbs)
 if key in seen:continue
 seen.add(key)
 hist[('orbit sizes',tuple(sorted(Counter(map(len,orbs)).items())))]+=1
 # Only groups free outside H could satisfy fixed-space theorem.
 if len(orbs)!=27 or any(len(o)!=27 for o in orbs):continue
 # third-point table records all third points from distinct exterior points.
 O=np.array(orbs); lab=np.empty(729,dtype=np.int16)
 for i,o in enumerate(O):lab[o]=i
 # bitmask of orbit labels among third points for pairs of distinct points in each orbit pair.
 masks=np.zeros((27,27),dtype=np.uint32)
 for i in range(27):
  for j in range(i,27):
   a=third[O[i][:,None],O[j][None,:]]
   if i==j:a=a[~np.eye(27,dtype=bool)]
   m=sum(1<<int(t) for t in np.unique(lab[a])); masks[i,j]=m;masks[j,i]=m
 internal=[i for i in range(27) if not (int(masks[i,i])>>i&1)]
 # Each orbit must contain one point for each quotient coordinate.
 assert all(len(set(tuple(vectors[x,:3]) for x in o))==27 for o in orbs)
 for quad in quads:
  qset=set(quad); cand=internal; edges=set();
  for i,j in combinations(cand,2):
   if ((int(masks[i,i])>>j)&1) or ((int(masks[j,j])>>i)&1):continue
   # Check fixed short direction on secant; compare equal quotient coordinates only.
   a=sorted((tuple(vectors[x,:3]),tuple(vectors[x,3:])) for x in orbs[i]); b=sorted((tuple(vectors[x,:3]),tuple(vectors[x,3:])) for x in orbs[j]);
   if any(norm(tuple((u-v)%3 for u,v in zip(x,y))) in qset for (_,x),(_,y) in zip(a,b)):continue
   edges.add((i,j))
  good3=[]; good4=[]
  for t in combinations(cand,3):
   if not all(e in edges for e in combinations(t,2)):continue
   i,j,k=t
   if (int(masks[i,j])>>k)&1:continue
   good3.append(t)
  for t in combinations(cand,4):
   if all(z in good3 for z in combinations(t,3)):good4.append(t)
  hist[('cap census',len(cand),len(edges),len(good3),len(good4))]+=1
  if good4:solutions.append((f,quad,good4))
print('distinct partitions',len(seen),'hist',hist,'solutions',len(solutions),flush=True)
