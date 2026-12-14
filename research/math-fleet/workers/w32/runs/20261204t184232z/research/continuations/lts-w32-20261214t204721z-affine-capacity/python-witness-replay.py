from itertools import product
from collections import Counter
from math import gcd
from functools import reduce
A=[(0,0),(-79,-69),(-69,10),(-10,-79),(-20,25),(49,15),(-30,-54),(59,94)]
B=[(-20,11),(49,1),(-30,-68),(59,80),(-19,-36),(-9,43),(-78,53),(-88,-26)]
def norm(z):
    x,y=z
    return ((2*x-y)**2+3*y*y)//4
def d(a,b):
    return norm((a[0]-b[0],a[1]-b[1]))
L={d(a,b) for a,b in product(A,B)}
assert len(L)==38 and reduce(gcd,L)==1
assert [sum(d(a,b)%p==0 for a,b in product(A,B)) for p in [7,13,61]]==[36,34,1]
for U,V,Q in [(A[:4],B[:4],427),(A[:4],B[4:],793),(A[4:],B[:4],793),(A[4:],B[4:],427)]:
    Z={(a[0]-b[0],a[1]-b[1]) for a,b in product(U,V)}
    H=Counter(map(norm,Z)); pairs={}
    for a,a2 in product(U,U):
        if a==a2: continue
        W=Counter((d(a,b),d(a2,b)) for b in V)
        R={(y-x)%Q for x,y in W}
        assert len(R)==1 and next(iter(R))!=0 and max(W.values())<=2
        pairs.setdefault(next(iter(R)),set()).update(W)
    assert max(H.values())==1 and len(pairs)==8 and min(map(len,pairs.values()))==4
print("64 mixed edges; exact 38-label primitive witness and four distance-pair checks passed")
