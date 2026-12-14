from collections import Counter
from math import gcd, prod
from functools import reduce
from itertools import product
A=[(7,-1),(-5,-9),(9,8),(-6,9),(17,6),(-8,-18),(17,19),(2,-19),(-22,-18),(-24,-15),(23,19),(-24,-6),(24,6),(-25,-15),(1,23),(-24,-22),(15,-12),(-25,-22),(-3,22),(16,-12),(-24,1),(-9,-28),(-2,-26),(24,26)]
B=[(-4,-9),(6,9),(8,-1),(9,9),(11,8),(10,-1),(-12,-9),(11,-1),(0,-15),(-7,-18),(-17,-1),(-18,-1),(16,19),(-1,-19),(-21,-18),(22,6),(22,19),(-14,12),(22,26),(-7,21),(21,28),(-1,-26),(9,-20),(-11,19)]
P=[7,13,43,61]
roots=[(2,4),(3,9),(6,36),(13,47)]
strips=[({5,6},{0,6}),({7,8,9},{0,11,12}),(set(range(13,21)),set(range(12,20))),(set(range(49,61)),set(range(6))|set(range(55,61)))]
def norm(a,b=(0,0)):
    x,y=(a[0]-b[0],a[1]-b[1]); return ((2*x-y)**2+3*y*y)//4
assert len(set(A+B))==48
hist=Counter(norm(a,b) for a,b in product(A,B))
assert len(hist)==276 and reduce(gcd,hist)==1
assert max(map(norm,A+B))==691 and 4*691<prod(P)
active=[sum(n for L,n in hist.items() if L%p==0) for p in P]
assert active==[152,123,45,37]
pin=(-25,-15); L=823
assert pin in A and [b for b in B if norm(pin,b)==L]==[(8,-1)]
counts=[]
for p,(r,s),(U,V) in zip(P,roots,strips):
    assert len(U)==len(V) and (r*r+r+1)%p==(s*s+s+1)%p==0
    project=lambda a: ((a[0]+r*a[1])%p,(a[0]+s*a[1])%p)
    assert all((u in U)!=(v in V) for u,v in map(project,A+B))
    u0,v0=project(pin)
    counts.append(sum((u in U)!=(v in V) and ((u-u0)*(v-v0)-L)%p==0 for u,v in product(range(p),repeat=2)))
assert counts==[1,3,13,19]
def f(k,r):
    a,t=divmod(k,r); return r*a*(a-1)//2+t*a
for k in range(2,13):
    rhs=k**k*L**(k*k//4)
    lhs=prod(p**(2*f(k,r)) for p,r in zip(P,counts))
    uniform=max(prod(p for p,r in zip(P,counts) if r<=m)**(2*f(k,m)) for m in range(1,k+1))
    assert (lhs>rhs)==(k>=5) and uniform<=rhs
print('Python exact replay: 576 mixed edges, 276 positive labels, primitive gcd=1, R^2=691, active edge counts',active,'local circle counts',counts,'mixed first exclusion=5, no uniform exclusion through 12')
