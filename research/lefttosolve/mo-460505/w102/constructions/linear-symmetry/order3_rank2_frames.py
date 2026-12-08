from itertools import product, combinations
from collections import Counter
D=list(product(range(3),repeat=3))
def norm(v):
    a=next((x for x in v if x),0)
    return tuple(a*x%3 for x in v)
P=sorted({norm(v) for v in D}-{(0,0,0)})
U={x for x in P if x[2]==0}
def add(x,y): return tuple((a+b)%3 for a,b in zip(x,y))
def neg(x): return tuple(-a%3 for a in x)
def cap(Q):
    return all(norm(add(a,b)) not in Q and norm(add(a,neg(b))) not in Q for a,b in combinations(Q,2))
Q={frozenset(x) for x in combinations(P,4) if cap(x)}
assert len(Q)==234
maps=[]
for a,b,c,d,e,f in product(range(3),repeat=6):
    if (a*d-b*c)%3==0: continue
    for g in (1,2):
        M={x:norm(((a*x[0]+b*x[1]+e*x[2])%3,(c*x[0]+d*x[1]+f*x[2])%3,g*x[2]%3)) for x in P}
        assert len(set(M.values()))==13 and {M[x] for x in U}==U
        maps.append(M)
assert len(maps)==864
print('quadrangles',len(Q),'line-preserving linear maps',len(maps),'intersection histogram',sorted(Counter(len(x&U) for x in Q).items()))
left=Q.copy()
while left:
    q=min(left,key=lambda x:sorted(x)); orbit={frozenset(M[x] for x in q) for M in maps}
    assert orbit<=left and len({len(x&U) for x in orbit})==1
    print('type',len(q&U),'orbit size',len(orbit),'representative',sorted(sum(a*3**i for i,a in enumerate(v)) for v in q))
    left-=orbit
