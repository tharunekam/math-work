"""Exact coordinate and integer replay for affine companions of a (3,3,1) map.
This verifies the linear algebra and arithmetic, not the existence of a geometry.
"""
from itertools import product, combinations
from collections import Counter

V=tuple(product(range(3),repeat=7))
Z=V[0]
def add(*xs): return tuple(sum(a)%3 for a in zip(*xs))
def mul(i,x): return tuple(i*a%3 for a in x)
def neg(x): return mul(2,x)
def N(x): return (x[3],x[4],0,x[5],x[6],0,0)
def g(x): return add(x,N(x))
def A(x,i): return add(g(x),mul(i,b))
def canon(x): return min(x,neg(x))
def span(*xs): return frozenset(add(*(mul(i,x) for i,x in zip(c,xs))) for c in product(range(3),repeat=len(xs)))
def dirs(U): return {canon(x) for x in U if x!=Z}
H=frozenset(x for x in V if N(x)==Z)
E=frozenset(x for x in V if N(N(x))==Z)
F=frozenset(N(N(x)) for x in V)
M=frozenset(N(x) for x in V)
b=(0,0,1,0,0,0,0)
assert (len(H),len(E),len(F),len(M),len(H&M))==(27,243,9,81,9)
assert b in H-M
assert all(add(x,g(x),g(g(x)))==N(N(x)) for x in V)
print('spaces H,E,F,M,H intersect M',len(H),len(E),len(F),len(M),len(H&M))

# All invariant 3-spaces on which the restriction has one length-three block.
# Each has exactly 18 vectors outside E, all cyclic generators.
Kset={span(x,N(x),N(N(x))) for x in V if x not in E}
assert len(Kset)==108
for K in Kset:
    assert len(K)==27 and len(K&E)==9 and K&E==frozenset(N(x) for x in K)
    assert len(K&M)==9 and len(K&H)==3
    assert all(g(x) in K for x in K)
    assert b not in {add(x,y) for x in K for y in M}

def cosets(K):
    remaining=set(V)
    while remaining:
        x=min(remaining); C=frozenset(add(x,y) for y in K)
        remaining-=C
        yield C
for K in Kset|{H}:
    Cs=tuple(cosets(K)); assert len(Cs)==81
    for i in range(3):
        fixed=[C for C in Cs if frozenset(A(x,i) for x in C)==C]
        if K==H:
            assert len(fixed)==9 and set().union(*fixed)==E
        elif i==0:
            assert len(fixed)==9 and all(len(C&H)==3 and len(C&E)==9 for C in fixed)
        else: assert not fixed
print('108 cyclic subspaces; 26487 coset-action tests including the 243 fixed-host tests')

# Every affine companion has 648 outside-E point orbits; inside E,
# orbit lines are ordinary affine lines (or fixed points for i=0).
for i in range(3):
    remaining=set(V); by=Counter(); inside=Counter()
    while remaining:
        x=min(remaining); O=frozenset((x,A(x,i),A(A(x,i),i)))
        assert A(A(A(x,i),i),i)==x
        remaining-=O
        if x in E:
            assert O<=E
            if len(O)==1: by['fixed']+=1; continue
            assert len(O)==3 and add(*O)==Z
            inside[canon(add(A(x,i),neg(x)))]+=1
            by['inside-lines']+=1
        else:
            assert len(O)==3 and O.isdisjoint(E) and add(*O)==N(N(x))!=Z
            by['outside-noncollinear']+=1
    assert by['outside-noncollinear']==648
    assert by['fixed']==(27 if i==0 else 0)
    expected={canon(x) for x in (F if i==0 else {add(mul(i,b),f) for f in F}) if x!=Z}
    assert set(inside)==expected and set(inside.values())==({18} if i==0 else {9})
    print('companion',i,dict(by),'inside directions',len(inside),'lines per direction',set(inside.values()))

# Fixed translate equations. A stable orbit has gP=P+c; g^3P=P+N^2 c.
# Enumerate all possible shifts, including ones with no fixed representative.
# N-image multiplicity is 27, and division by |S| counts distinct translates.
image=Counter(N(x) for x in V)
assert len(image)==81 and set(image.values())=={27}
for s in [Z]+sorted(dirs(H)):
    S=span(s)
    shifts=[c for c in V if N(N(c)) in S]
    pattern=Counter()
    for c in shifts:
        counts=[]
        for i in range(3):
            target={add(y,neg(c),neg(mul(i,b))) for y in S}
            count=sum(image[v] for v in target)//len(S)
            counts.append(count)
        if s!=Z and s not in F:
            assert counts==[9,9,9]
        else:
            assert all(n in (0,27) for n in counts) and sum(n!=0 for n in counts)<=1
            if s==Z: assert sum(n!=0 for n in counts)==1
        pattern[tuple(counts)]+=1
    if s==Z or s in {(0,0,1,0,0,0,0),(0,1,0,0,0,0,0)}:
        print('shift pattern',s,dict(pattern))
print('fixed-translate equations checked for every compatible shift and all 13 fixed directions')

# Integer consequences.  r is j/3, U is the common outside-F stabilized-orbit count.
# B0 is the number of fixed nonvector orbits with 9 E-points; B1,B2 likewise.
# B0<=3-r if q=1 (parallel line pair counting); B1,B2<=3 if q=1, zero if q=2.
for q in range(3):
    rows=[]
    for r,U,B0,B1,B2 in product(range(q+1),range(9),range(5),range(5),range(5)):
        if q==0 and B0: continue
        if q==1 and (B0>3-r or B1>3 or B2>3): continue
        if q==2 and (B1 or B2): continue
        a=(8-U-2*r-2*B0,8-U-2*B1,8-U-2*B2)
        if any(x<0 or x%3 for x in a): continue
        rows.append((r,U,B0,B1,B2,*(x//3 for x in a)))
    print('q',q,'rows',len(rows),'U',sorted({row[1] for row in rows}),'(r,B0)',sorted({(row[0],row[2]) for row in rows}))
    if q in (0,2): assert {row[1] for row in rows}=={2,5,8}
    if q==2:
        assert all((row[0]+row[2]) in (0,3) for row in rows)
        assert all(row[0]+row[2]==0 or row[1]==2 for row in rows)
print('PASS: coordinate checks and necessary integer relaxation')
