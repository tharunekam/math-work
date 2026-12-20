from itertools import product,combinations
from functools import reduce
from operator import xor
V=[v for v in product(range(3),repeat=5) if next((x for x in v if x),0)==1]
idx={v:i for i,v in enumerate(V)}
def norm(v):
 f=next(x for x in v if x);return tuple(f*x%3 for x in v)
H=[sum(1<<j for j,w in enumerate(V) if sum(a*b for a,b in zip(v,w))%3==0) for v in V]
assert len(V)==121 and all(x.bit_count()==40 for x in H)
e=[idx[tuple(int(i==j) for i in range(5))] for j in range(5)]
for r in (3,4):
 ds=[(1,0,0,0),(0,1,0,0),(1,1,0,0) if r==3 else (0,0,1,0)]
 A=frozenset(idx[norm((a,)+d)] for d in ds for a in range(3)); p=e[0];z=e[1]
 for mode in ('pure','v4'):
  n=4 if mode=='pure' else 5; T=A if mode=='pure' else A-{z}; base=reduce(xor,(H[x] for x in T),0)
  for j in range(6-r):
   fixed=tuple(e[r:r+j]);C=[x for x,v in enumerate(V) if x not in A and x not in fixed and all(a==0 for a in v[r+j:])]
   start=reduce(xor,(H[x] for x in fixed),base);count=[0]*4
   for b in combinations(C,n-j):
    B=fixed+b;y=reduce(xor,(H[x] for x in b),start);count[0]+=1
    if y.bit_count()!=60:continue
    count[1]+=1;sl=(y&H[p]).bit_count()
    if sl not in ((24,) if p in B else (15,21)):continue
    count[2]+=1
    if mode=='pure':
     slices=[(y&H[x]).bit_count() for x in A]
     if sorted(slices)!=[18]*6+[24]*3:continue
    else:
     if (y&H[z]).bit_count()!=27 or any((y&H[x]).bit_count()!=18 for x in T):continue
    if any((y&H[x]).bit_count()!=24 for x in B):continue
    count[3]+=1
   print(r,mode,j,count,flush=True)
