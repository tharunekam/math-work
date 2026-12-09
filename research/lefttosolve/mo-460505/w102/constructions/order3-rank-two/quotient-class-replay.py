"""Independent physical-coordinate replay of eight affine-centralizer classes.
Uses all 486 anchor stabilizers and all 9 fixed translations, not DSU/generator closure.
"""
from itertools import product, combinations
from collections import Counter
# Encode the two Jordan chains as physical coordinates (t,j,a) in each chain.
V=tuple(product(range(3),repeat=6)); Z=(0,)*6; anchor=(1,0,0,0,0,0)
def add(x,y):return tuple((a+b)%3 for a,b in zip(x,y))
def neg(x):return tuple(-a%3 for a in x)
def scale(i,x):return tuple(i*a%3 for a in x)
def g(x):return (x[0],(x[0]+x[1])%3,(x[1]+x[2])%3,x[3],(x[3]+x[4])%3,(x[4]+x[5])%3)
def lab(x):return sum(a*3**i for i,a in enumerate(x))
def decode(z):return tuple(z//3**i%3 for i in range(6))
orb={}; O=[]
for z in range(729):
    x=decode(z)
    if not (x[0] or x[3]) or x in orb:continue
    o=(x,g(x),g(g(x)));assert len(set(o))==3 and g(o[-1])==x
    for y in o:orb[y]=len(O)
    O.append(o)
assert len(O)==216 and O[0][0]==anchor

def rank(K):
    # Independent rank computation via direct closure of the span, not elimination.
    S={Z};x=K[0]
    for y in K[1:]:
        d=add(y,neg(x))
        if d not in S:S={add(z,scale(i,d)) for z in S for i in range(3)}
    return {3**i:i for i in range(7)}[len(S)]

def canonical(K):return tuple(sorted({orb[x] for x in K})[1:])
# Normalized rows from the full raw domain.
rows=set();ranks=Counter();labels=Counter()
for a,b in combinations(range(1,216),2):
    K=O[0]+O[a]+O[b]
    diffs={min(add(x,neg(y)),add(y,neg(x))) for x,y in combinations(K,2)}
    if len(diffs)!=36:continue
    r=rank(K);ranks[r]+=1
    if r<5:continue
    rows.add((a,b))
    T=[(x[0],x[3]) for x in (K[0],K[3],K[6])]
    labels[sum(x==y for x,y in combinations(T,2))]+=1
assert ranks=={4:27,5:4374,6:10935} and len(rows)==15309 and labels=={0:12150,1:3159}
print('physical raw census',dict(ranks),dict(labels))

# All anchor stabilizers, parameterized directly by the image of second cyclic
# generator. Its second-chain top coefficient must be nonzero. The first chain
# is fixed pointwise; each chain is a length-three Jordan module.
def N(x):return add(g(x),neg(x))
E1=(1,0,0,0,0,0);E2=(0,0,0,1,0,0)
base=(E1,N(E1),N(N(E1)))
# A commuting linear map is determined by images of the two cyclic generators.
def transform(x,a,b):
    out=Z
    for t,v in zip(x,(a,N(a),N(N(a)),b,N(b),N(N(b)))):out=add(out,scale(t,v))
    return out
M=[]
for b in V:
    if not b[3]:continue
    p=tuple(orb[transform(o[0],E1,b)] for o in O)
    assert p[0]==0 and len(set(p))==216
    M.append(p)
assert len(M)==486
# To normalize at x, find a second cyclic generator y with independent top
# coordinates, then invert the physical map by explicit enumeration of vectors.
# This does not use the ring inverse construction of the first implementation.
normal={}
def normalize(x):
    if x in normal:return normal[x]
    y=E2 if x[0] else E1
    assert (x[0]*y[3]-x[3]*y[0])%3
    # Direct map from physical coordinates, precompute six basis images once.
    B=(x,N(x),N(N(x)),y,N(y),N(N(y)))
    inv={}
    for z in V:
        out=Z
        for t,v in zip(z,B):out=add(out,scale(t,v))
        inv[out]=z
    assert len(inv)==729 and inv[x]==anchor
    normal[x]=inv;return inv
T=[x for x in V if g(x)==x];assert len(T)==9
# All fixed translations, all three possible distinguished point orbits,
# and every one of the 486 anchor stabilizers are traversed for each representative.
reps=[(6,7),(6,36),(6,39),(6,47),(6,64),(6,66),(6,92),(60,61)]
expected=[6561,2187,2187,729,1458,1458,486,243]
seen=set();sizes=[]
for (a,b),sz in zip(reps,expected):
    K=O[0]+O[a]+O[b];C=set()
    for t in T:
        L=tuple(add(x,t) for x in K)
        for x in (L[0],L[3],L[6]):
            inv=normalize(x);k=canonical(tuple(inv[y] for y in L))
            for p in M:C.add(tuple(sorted((p[k[0]],p[k[1]]))))
    assert len(C)==sz and min(C)==(a,b) and C<=rows and not (seen&C)
    seen|=C;sizes.append(len(C))
    print('representative',a,b,'size',len(C))
assert seen==rows
print('PASS: eight disjoint affine-centralizer classes cover all',len(seen),'normalized rows')
