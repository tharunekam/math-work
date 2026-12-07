from itertools import product, combinations
from collections import Counter


def sub(a,b):
    return tuple((x-y)%3 for x,y in zip(a,b))


def neg(a):
    return tuple((-x)%3 for x in a)


def direction(a):
    assert any(a)
    return a if next(x for x in a if x)==1 else neg(a)


n=6
points=[tuple(int(i==j) for j in range(n)) for i in range(n)]
roots={sub(points[a],points[b]):(a,b) for a in range(n) for b in range(n) if a!=b}
assert len(roots)==n*(n-1)
root_cases=Counter()
for r,(a,b) in roots.items():
    for s,(c,d) in roots.items():
        expected=(d,b) if a==c and b!=d else (a,c) if b==d and a!=c else (b,a) if a==d and b==c else None
        assert roots.get(sub(r,s))==expected, (a,b,c,d)
        root_cases['shared_head' if a==c and b!=d else 'shared_tail' if b==d and a!=c else 'reverse' if a==d and b==c else 'not_root']+=1

V=list(product(range(3),repeat=3)); zero=(0,0,0); nonzero=[v for v in V if v!=zero]
D=sorted(set(map(direction,nonzero))); ix={d:i for i,d in enumerate(D)}
def mask(vecs):
    m=0
    for v in vecs: m|=1<<ix[direction(v)]
    return m

def scale_add(a,b,i,j): return tuple((i*x+j*y)%3 for x,y in zip(a,b))
lines={mask([scale_add(u,v,i,j) for i,j in product(range(3),repeat=2) if i or j]) for u,v in combinations(D,2)}
assert len(lines)==13 and all(m.bit_count()==4 for m in lines)
tetrahedra=set(); actual=set(); counts=Counter()
for u,v,w in combinations(nonzero,3):
    edges=[u,v,w,sub(u,v),sub(u,w),sub(v,w)]
    m=mask(edges); actual.add(m)
    span={scale_add(u,v,i,j) for i,j in product(range(3),repeat=2)}
    if v!=neg(u) and w not in span:
        tetrahedra.add(m); assert m.bit_count()==6
    else:
        assert any(m&l==l for l in lines)
assert actual==lines|tetrahedra
for s in range(1<<len(D)):
    k4=any(s&m==m for m in actual)
    geometric=any(s&m==m for m in lines|tetrahedra)
    assert k4==geometric
    counts['K4-free' if not k4 else 'contains_K4']+=1

n=4; P=[tuple(int(i==j) for j in range(n)) for i in range(n)]
E=list(combinations(range(n),2)); root4={sub(P[a],P[b]):(a,b) for a in range(n) for b in range(n) if a!=b}
F=list(product(range(3),repeat=n)); tested_links=0; triangles_checked=0
for bits in range(1<<len(E)):
    edges={e for i,e in enumerate(E) if bits>>i&1}
    def has(a,b): return tuple(sorted((a,b))) in edges
    S={r for r,(a,b) in root4.items() if has(a,b)}
    def adj(u,v): return sub(u,v) in S
    k4=any(adj(r,s) and adj(r,t) and adj(s,t) for r,s,t in combinations(S,3))
    assert k4==(len(edges)==6)
    for r in S:
        a,b=root4[r]; tips=sum(has(a,c) and has(b,c) for c in range(n))
        assert sum(adj(s,r) for s in S)==2*tips+1
        tested_links+=1
    def colour(x,y):
        a,b=root4[sub(x,y)]; a,b=sorted((a,b))
        return (a,b,int(x[a]!=0 and y[a]!=0))
    for x in F:
        for r,s in combinations(S,2):
            if not adj(r,s): continue
            y=sub(x,neg(r)); z=sub(x,neg(s))
            assert not (colour(x,y)==colour(x,z)==colour(y,z))
            triangles_checked+=1
print('root pairs',sum(root_cases.values()),dict(root_cases))
print('projective points',len(D),'lines',len(lines),'tetrahedral masks',len(tetrahedra),'actual K4 masks',len(actual),'subsets',dict(counts))
print('base graphs',1<<len(E),'common-neighbor checks',tested_links,'rooted triangle checks',triangles_checked)
