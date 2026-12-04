"""Exhaust the entire split-coordinate plane over a different good prime."""

from collections import Counter
from itertools import combinations,product
from math import comb,isqrt

P=547
W=475
assert all(P%k for k in range(2,isqrt(P)+1))
assert W!=1 and pow(W,13,P)==1
Q=[(pow(W,j,P),pow(W,-j,P)) for j in range(13)]
old={(2-a-b)%P for a,b in Q[1:]}
assert len(old)==6 and not {0,1}&old
for (a,b),(c,d),(e,f) in combinations(Q,3):
    assert ((a-c)*(b-f)-(a-e)*(b-d))%P
grid=set(Q)
hist=Counter()
accepted=0
for x,y in product(range(P),repeat=2):
    k=sum((x-a)*(y-b)%P in old for a,b in Q)
    if (x,y) in grid:
        assert k==12
        accepted+=comb(k,3)
    else:
        hist[k]+=1
        assert k<3
assert sum(hist.values())+len(grid)==P**2
print("prime, order-thirteen root, points",P,W,P**2)
print("nongrid old spokes histogram",dict(sorted(hist.items())))
print("grid points, simultaneous anchor triples", len(grid),accepted)
