"""Exact all-grade replay for a nonconical relative transfer obstruction on ten vertices."""

from collections import Counter
from RelativeTransferLattice import all_faces, entry, minor_det


vertices = list(range(10))
old = all_faces(range(6),2)
triangles = [frozenset(map(int,t)) for t in '012 023 034 045 015 245 135 124 235 134'.split()]
e, f, p, q = [frozenset(map(int,t)) for t in ('07','78','67','89')]
marked = old + [e,f]
rows = marked + [p,q]


def kept(s):
    return any(t<=s for t in rows)


K = {s for size in range(11) for s in all_faces(vertices,size) if not kept(s)}
assert all(any(v in g for g in rows) for v in vertices)
working = K.copy()
lowers = sorted((s for s in K if 8 in s and 6 not in s),key=lambda s:(-len(s),sorted(s)))
for s in lowers:
    upper = s|{6}
    assert {t for t in working if s<t}=={upper}
    working.remove(s)
    working.remove(upper)
assert all(8 not in s and s|{9} in working for s in working)

faces = [[s for s in all_faces(vertices,i) if kept(s)] for i in range(11)]


def boundary(s):
    return [(s-{v},entry(s-{v},s)) for v in s if kept(s-{v})]


def contraction(s):
    # H + cone_9 o pi, where pi sends vertex 8 to 6 and fixes all others.
    ret = []
    if 8 in s and 6 not in s:
        ret.append((s|{6},entry(s,s|{6})))
    if 8 not in s:
        image, sign = s, 1
    elif 6 in s:
        return ret
    else:
        image, sign = (s-{8})|{6}, (-1 if 7 in s else 1)
    if kept(image) and 9 not in image:
        ret.append((image|{9}, sign*entry(image,image|{9})))
    return ret


for grade in faces:
    for s in grade:
        ans=Counter()
        for first,second in ((boundary,contraction),(contraction,boundary)):
            for a,wa in first(s):
                for b,wb in second(a):
                    ans[b]+=wa*wb
        assert {b:v for b,v in ans.items() if v}=={s:1}

left=set(triangles) | {s for s in faces[3] if p<=s}
right=set(faces[3])-left
assert all(not q<=s for s in left) and all(not p<=s for s in right)
assert all(any(r<=s for s in left) and any(r<=s for s in right) for r in marked)
assert len(p|q)==4
seen={p}
while True:
    next_seen=seen|{r for t in seen for r in rows if r!=t and len(t|r)==3}
    if seen==next_seen:
        break
    seen=next_seen
assert seen==set(rows)
assert all(any(r<=s and sum(t<=s for t in rows)==1 for s in faces[3]) for r in rows)


def transfer(r,h):
    return sum(entry(r,c)*entry(c,h) for c in left)


for h in faces[4]:
    assert all(transfer(r,h)==sum(entry(r,c)*entry(c,h) for c in triangles) for r in old)
for i,c in enumerate(triangles):
    h=c|{9}
    assert all(transfer(r,h)==entry(c,h)*entry(r,c) for r in old)
    assert transfer(e,h)==transfer(f,h)==0
he, hf = p|e|{9}, p|f|{9}
assert all(transfer(r,he)==transfer(r,hf)==0 for r in old)
assert abs(transfer(e,he))==abs(transfer(f,hf))==1
assert transfer(e,hf)==transfer(f,he)==0
minorrows = [frozenset(map(int,t)) for t in '01 02 03 04 12 13 14 23 24 34'.split()]+[e,f]
minorcols = [c|{9} for c in triangles]+[he,hf]
det = minor_det([[transfer(r,h) for h in minorcols] for r in minorrows])
assert abs(det)==2
print('collapses removing vertex 8',len(lowers),'remaining cone faces including empty',len(working))
print('relative ranks',list(map(len,faces)),'left/right middle',len(left),len(right))
print('full relative contraction checked on',sum(map(len,faces)),'basis faces; physical 12-minor',det)
