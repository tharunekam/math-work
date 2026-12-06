"""Independent exact replay using explicit vector sets and signed coordinate symmetry.
Only the short cap of the fixed host is preserved by the symmetry; the local
oriented Steiner system is not used in this necessary-condition test.
"""
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter
V=list(product(range(3),repeat=3)); Z=V[0]
idx={v:i for i,v in enumerate(V)}
A=[[idx[tuple((a+b)%3 for a,b in zip(x,y))] for y in V] for x in V]
N=[A[i][i] for i in range(27)]
D=set(range(27))
short={i for i,v in enumerate(V) if all(v)}
def summ(*sets):
    r={0}
    for s in sets:r={A[a][b] for a in r for b in s}
    return frozenset(r)
def shift(s,t):return frozenset(A[t][x] for x in s)
def neg(s):return frozenset(N[x] for x in s)
# Independent canonicalization by lexicographically least translated tuple.
cs=set()
for tail in combinations(range(1,27),3):
    c=(0,)+tail
    if any(A[A[a][b]][d]==0 for a,b,d in combinations(c,3)):continue
    if any(A[a][N[b]] in short for a,b in combinations(c,2)):continue
    cs.add(min(tuple(sorted(shift(c,N[a]))) for a in c))
cs=sorted(cs);assert len(cs)==40
bad=[neg(summ(c,c,c)) for c in cs]
triples=[]
for i,j,k in combinations_with_replacement(range(40),3):
    s=summ(cs[i],cs[j],cs[k])
    if len(s)<=18:
        triples.append((frozenset((i,j,k)),D-neg(s)))
assert len(triples)==1702
# Construct all distinct projective tests g=(1,0),(0,1),(1,1),(1,-1)
# by checking B(g,h) at all 4 nonzero projective arguments h, not span ranks.
P=((1,0),(0,1),(1,1),(1,2))
def scalar(a,x):return (0,x,N[x])[a]
def ev(a,b,c,g,h):
    x,y=g;z,w=h
    return A[A[scalar(x*z%3,a)][scalar(y*w%3,b)]][scalar((x*w+y*z)%3,c)]
all_b=set()
for a,b,c in product(range(1,27),repeat=3):
    if all(ev(a,b,c,g,h)!=0 for g in P for h in P):all_b.add((a,b,c))
assert len(all_b)==13104
# Signed coordinate permutations preserve the set of all eight nonzero short
# vectors and therefore transport every necessary condition bijectively.
trans=[]
for p in permutations(range(3)):
    for sign in product((1,2),repeat=3):
        trans.append([idx[tuple(sign[i]*v[p[i]]%3 for i in range(3))] for v in V])
assert len({tuple(t) for t in trans})==48
remaining=set(all_b); reps=Counter(); weighted_C=weighted_triples=weighted_L=survivors=0
while remaining:
    a,b,c=min(remaining)
    orb={(t[a],t[b],t[c]) for t in trans}
    assert orb<=remaining
    remaining-=orb; mult=len(orb);reps[mult]+=1
    diag={ev(a,b,c,g,g) for g in P}
    assert len(diag)==4 and 0 not in diag
    eligible={i for i,s in enumerate(bad) if diag.isdisjoint(s)}
    if not eligible:continue
    weighted_C+=mult
    comps={shift(comp,s) for indices,comp in triples if indices<=eligible for s in D}
    if not comps:continue
    weighted_triples+=mult
    planes={g:{ev(a,b,c,g,h) for h in product(range(3),repeat=2)} for g in P}
    for l,m in product(range(27),repeat=2):
        lv={g:A[scalar(g[0],l)][scalar(g[1],m)] for g in P}
        if any(lv[g] in planes[g] for g in P):continue
        weighted_L+=mult
        d={0}
        for g in P:
            v=ev(a,b,c,g,g);d|={A[v][lv[g]],A[v][N[lv[g]]]}
        assert len(d)==9
        if any(d<=comp for comp in comps):
            survivors+=mult
            raise AssertionError((a,b,c,l,m))
assert weighted_C==8928 and weighted_triples==8928 and weighted_L==1036800
print('translation_classes',len(cs),'small_sum_triples',len(triples))
print('signed_coordinate_orbit_sizes',dict(reps),'weighted_B',sum(k*v for k,v in reps.items()))
print('weighted_B_with_C',weighted_C,'weighted_B_with_triples',weighted_triples,'weighted_extensions',weighted_L,'survivors',survivors)
