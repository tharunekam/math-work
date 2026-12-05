from itertools import combinations
from functools import lru_cache
from hashlib import sha256

def masks(n,k):
    return [sum(1<<i for i in e) for e in combinations(range(n),k)]
parent = [(1,2,3),(0,2,4),(3,4,5),(0,3,6),(1,5,6),(0,2,7),
          (1,3,7),(0,4,7),(2,4,7),(2,6,7),(1,4,8),(0,5,8),
          (2,6,8),(2,7,8),(6,7,8),(0,1,9),(2,5,9),(4,6,9),
          (5,7,9),(3,8,9),(0,1,10),(2,5,10),(4,6,10),(5,7,10),
          (3,8,10),(0,9,10),(1,9,10),(3,9,10),(8,9,10)]
link = [(0,8),(1,5),(1,6),(2,9),(2,10),(3,4),(3,5),(4,5),(5,6),(7,9),(7,10)]
D = {sum(1<<v for v in e) for e in parent}
E = D | {sum(1<<v for v in e) | (1<<11) for e in link}
assert len(D)==29 and len(E)==40
Q=masks(12,5)
assert all(any(q&e==e for e in E) for q in Q)
print('twelve cover',len(E),'present',220-len(E),'five-sets',len(Q),flush=True)
P=masks(11,2)
R=[q for q in masks(11,4) if not any(q&e==e for e in D)]
H=[sum(1<<j for j,q in enumerate(R) if q&p==p) for p in P]
options=[[i for i,p in enumerate(P) if p&q==p] for q in R]
assert all(any((sum(1<<v for v in e)&q)==sum(1<<v for v in e) for e in link) for q in R)
print('parent caps',len(R),flush=True)
# Exact branching on a first uncovered cap; bound by maximum coverage of one pair.
@lru_cache(None)
def search(b,rem):
    if not rem:return True
    if not b:return False
    if max((h&rem).bit_count() for h in H)*b<rem.bit_count():return False
    j=(rem&-rem).bit_length()-1
    return any(search(b-1,rem&~H[i]) for i in options[j])
assert not search(10,(1<<len(R))-1)
print('no ten-pair link',search.cache_info(),flush=True)
