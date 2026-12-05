"""A primitive relative transfer lattice with no basis among its actual higher columns."""
from collections import Counter
from itertools import combinations
from RelativeTransferLattice import all_faces, entry, minor_det


def sheet(p, first):
    ring=list(range(first,first+3*p))
    center=first+3*p
    faces=[]
    for j,x in enumerate(ring):
        y=ring[(j+1)%len(ring)]
        b=j%3
        c=(j+1)%3
        faces.extend(frozenset(t) for t in [(x,y,c),(x,b,c),(center,x,y)])
    return faces,center+1


def orient_and_tree(tris):
    edges=sorted({frozenset(e) for t in tris for e in combinations(t,2)},key=lambda s:sorted(s))
    base={frozenset(e) for e in [(0,1),(1,2),(0,2)]}
    adj={e:[j for j,t in enumerate(tris) if e<=t] for e in edges}
    signs={0:1}; tree=[]
    while len(signs)!=len(tris):
        for e in edges:
            if e in base:
                continue
            i,j=adj[e]
            if (i in signs)==(j in signs):
                continue
            if j in signs:
                i,j=j,i
            signs[j]=-signs[i]*entry(e,tris[i])*entry(e,tris[j])
            tree.append(e)
            break
        else:
            raise AssertionError('disconnected interior tree')
    assert all(sum(signs[j]*entry(e,tris[j]) for j in adj[e])==0 for e in edges if e not in base)
    z=[signs[j] for j in range(len(tris))]
    flux=sum(z[j]*entry(frozenset({0,1}),t) for j,t in enumerate(tris))
    if flux<0:
        z=[-v for v in z]
        flux=-flux
    return z,tree,flux


s1,x=sheet(2,3)
s2,new=sheet(3,x)
apex=new+1
F=frozenset
old=s1+s2
old_edges={F(e) for t in old for e in combinations(t,2)}
e0=F({0,2})
attach=F({0,1,new})
base=old+[attach]
B={F(s) for t in base for size in range(4) for s in combinations(t,size)}
ambient=B | {s|{apex} for s in B}
K={s for s in ambient if len(s-{apex})<=1}
relative=ambient-K
rows=[s for s in relative if len(s)==2]
middle=[s for s in relative if len(s)==3]
higher=[s for s in relative if len(s)==4]
interface=old_edges-{e0}
left=set(old)|{e0|{apex}}
right=set(middle)-left
assert set(higher)=={t|{apex} for t in base}
assert len(interface)==62 and all(any(r<=t for t in left) and any(r<=t for t in right) for r in interface)
privateL={r for r in rows if not any(r<=t for t in right)}
privateR={r for r in rows if not any(r<=t for t in left)}
assert privateL=={e0} and len(privateR)==2 and interface|privateL|privateR==set(rows)
seen={e0}
while True:
    now=seen|{r for r in rows if any(r<=t and any(s<=t for s in seen) for t in middle)}
    if now==seen: break
    seen=now
assert seen==set(rows)

def bd(s):
    return [(s-{v},entry(s-{v},s)) for v in s if s-{v} in relative]

def cone(s):
    return [] if apex in s else [(s|{apex},entry(s,s|{apex}))]

for s in relative:
    out=Counter()
    for a,b in ((bd,cone),(cone,bd)):
        for t,u in a(s):
            for v,w in b(t):
                out[v]+=u*w
    assert {v:c for v,c in out.items() if c}=={s:1}

def transfer(r,h):
    return sum(entry(r,t)*entry(t,h) for t in left)

H=[t|{apex} for t in old]
for j,t in enumerate(old):
    assert all(transfer(r,H[j])==entry(t,H[j])*entry(r,t) for r in interface)
assert all(transfer(r,attach|{apex})==0 for r in interface)
z1,b1,p=orient_and_tree(s1)
z2,b2,q=orient_and_tree(s2)
assert (p,q)==(2,3)
cycle=[q*v for v in z1]+[-p*v for v in z2]
assert all(sum(v*entry(r,t) for v,t in zip(cycle,old))==0 for r in old_edges)
selection=b1+b2+[F({0,1})]
assert len(set(selection))==44 and set(selection)<=interface
matrix=[[transfer(r,h) for h in H] for r in selection]
# Deleting any one of the 45 actual nonzero columns must lose index 3 or 2.
determinants=[minor_det([row[:i]+row[i+1:] for row in matrix]) for i in range(45)]
assert list(map(abs,determinants))==list(map(abs,cycle))
print('relative rows, middle, higher',len(rows),len(middle),len(higher))
print('private left/right, marked',len(privateL),len(privateR),len(interface))
print('full chain contraction checked on',len(relative),'actual faces')
print('actual transfers',len(H),'nonzero and one zero; rank and fixed row selection',len(selection))
print('signed determinants of every deletion on the same 44 physical rows',dict(sorted(Counter(determinants).items())))
print('intrinsic lattice index per omitted triangle',dict(sorted(Counter(map(abs,cycle)).items())))

def full_simplex_repair(p,q):
    from math import gcd
    assert p>=2 and q>=2 and gcd(p,q)==1
    first, cursor=sheet(p,3)
    second, apex_vertex=sheet(q,cursor)
    cols=first+second
    z1,_,flux1=orient_and_tree(first)
    z2,_,flux2=orient_and_tree(second)
    assert (flux1,flux2)==(p,q)
    relation=[q*a for a in z1]+[-p*a for a in z2]
    seam=frozenset({0,1})
    A=[i for i,c in enumerate(first) if seam<=c]
    B=[len(first)+j for j,c in enumerate(second) if seam<=c]
    t=pow(q,-1,p)
    s=(t*q-1)//p
    assert 1<=t<p and 1<=s<q
    selected=A[:t]+B[:s]
    lifts=[]
    for i,c in enumerate(cols):
        if i not in selected:
            h=c|{apex_vertex}
            lifts.append([entry(d,h) for d in cols])
    anchor=selected[0]
    for other in selected[1:]:
        h=cols[anchor]|cols[other]
        assert len(h)==4
        paired=[i for i,c in enumerate(cols) if c<=h]
        assert set(paired)=={anchor,other}
        lifts.append([entry(c,h) for c in cols])
    lifts.append(relation)
    det=minor_det([list(row) for row in zip(*lifts)])
    assert abs(det)==1
    print('full ambient simplex coprime degrees',p,q,'Bezout chambers',t,s,
          'coefficient-completion determinant',det)


for p,q in ((2,3),(3,5),(3,7),(4,7),(5,8),(7,11)):
    full_simplex_repair(p,q)
