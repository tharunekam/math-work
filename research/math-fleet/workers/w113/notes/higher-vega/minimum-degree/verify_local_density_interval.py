from fractions import Fraction as F
from itertools import combinations, product
import json

c = F(1, 50_000_000)
r = 8*c
q0 = F(1, 2)
upper_margin = c*(1-11*r) - F(3, 25)*r - r*r/2
lower_margin = c*(1-2*r)**2 - F(3, 25)*r - F(2, 25)*r*r
assert min(upper_margin, lower_margin) > c/26
orientations = [(i,j) for i in range(5) for j in range(5) if (i-j)%5 in (1,4)]
def edge(i,j):
    return (i-j)%5 in (1,4)
def third(i,j):
    return next(k for k in range(5) if k not in (i,j) and not edge(i,k) and not edge(j,k))
def check(w,q):
    e2=2*sum(w[i]*w[(i+1)%5] for i in range(5))
    S=sum(t*t for t in w)
    raw=sum(w[i]*(q-w[i]-w[third(i,j)]) for i,j in orientations)
    assert raw==2*q-1+e2-S
    assert raw/10 <= (5*q-2)/25
    return 1
count=0
for z in product(range(-2,3), repeat=4):
    w=[F(20+x,100) for x in (*z,-sum(z))]
    for q in (q0-r,q0,q0+r):
        count+=check(w,q)
# On the balanced cycle, an optimal q-half for 2/5 <= q <= 3/5
# has two whole sites and the residue on a third. Check both
# endpoints of every affine candidate energy on that interval.
balanced=0
for i,j in combinations(range(5),2):
    for k in range(5):
        if k in (i,j):continue
        for q in (F(2,5),F(3,5)):
            x=[F(0)]*5;x[i]=x[j]=F(1,5);x[k]=q-F(2,5)
            assert sum(x[t]*x[(t+1)%5] for t in range(5)) >= (5*q-2)/25
            balanced+=1
print(json.dumps(dict(c=str(c),radius=str(r),lower_margin=str(lower_margin),upper_margin=str(upper_margin),
                       five_cycle_identities=count,balanced_affine_endpoints=balanced),sort_keys=True))
