from itertools import product,combinations
V=[v for v in product(range(3),repeat=5) if next((x for x in v if x),0)==1]
idx={v:i for i,v in enumerate(V)}
def norm(v):
 f=next(x for x in v if x);return tuple(f*x%3 for x in v)
H=[sum(1<<j for j,w in enumerate(V) if sum(a*b for a,b in zip(v,w))%3==0) for v in V]
assert len(V)==121 and all(h.bit_count()==40 for h in H)
ray=[]
for q,v in enumerate(V):
 lines=set()
 for j,w in enumerate(V):
  if j==q:continue
  lines.add(tuple(sorted((j,idx[norm(tuple((a+b)%3 for a,b in zip(v,w)))],idx[norm(tuple((2*a+b)%3 for a,b in zip(v,w)))]))))
 assert len(lines)==40 and set().union(*map(set,lines))==set(range(121))-{q}
 ray.append(tuple(map(frozenset,sorted(lines))))
from functools import reduce
from operator import xor
for rank in (3,4):
 ds=[(1,0,0,0),(0,1,0,0),(1,1,0,0) if rank==3 else (0,0,1,0)]
 A=frozenset(idx[norm((a,)+d)] for d in ds for a in range(3))
 counts=[0]*4
 for r in combinations(A,3):
  R=frozenset(r); S=A-R
  for q,lines in enumerate(ray):
   if q in R:continue
   fixed=[l for l in lines if l&R];free=[l for l in lines if not l&A]
   if any(l&S for l in fixed):continue
   for extras in combinations(free,3-len(fixed)):
    T=frozenset().union(*fixed,*extras)-R
    assert len(T)==6 and not T&A
    counts[0]+=1
    base=reduce(xor,(H[i] for i in S|T),0)
    for b in set(range(121))-(A|T):
     counts[1]+=1;y=base^H[b]
     if y.bit_count()!=60:continue
     counts[2]+=1
     if (y&H[b]).bit_count()!=24:continue
     if any((y&H[x]).bit_count()!=27 for x in R):continue
     if any((y&H[x]).bit_count()!=18 for x in S|T):continue
     counts[3]+=1
 print(rank,counts)
