"""Finite integral cochain certificate for a separated four-label two-cycle."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

BASE = ((0,0,1,2,1),(0,0,1,-2,0),(1,0,0,2,1),(1,0,0,-2,0),
        (0,0,2,1,0),(0,0,2,-1,0),(0,1,2,0,0),(0,1,-2,0,0),
        (1,0,0,0,-1),(0,1,0,0,0),(0,0,0,0,1),(0,0,2,0,0))
LABELS = ((0,0,0,0,0),(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),
          (0,0,0,1,0),(0,0,0,1,1))
ZERO=(0,0,0,0,0)
FACES=((3,4,5),(1,2,5),(0,2,4),(0,1,3))


def normalize(v):
    sign=next((1 if x>0 else -1 for x in v if x),1)
    return tuple(sign*x for x in v),sign


@lru_cache(None)
def det(columns):
    if not columns:
        return 1
    return sum((-1)**i * c[0] * det(tuple(row[1:] for j,row in enumerate(columns) if j!=i))
               for i,c in enumerate(columns) if c[0])


def face(a,b,c):
    live=[x for x in (a,-b,c) if x]
    old=[min(4,abs(x)) for x in live]
    groups=Counter(old)
    if len(live)==1 or len(groups)>2 or (len(live)==2 and len(groups)>1):
        return
    arc=None
    if len(live)==3:
        if len(groups)==1 and old[0] in (3,4):
            return
        if len(groups)==2:
            target,source=sorted(groups,key=lambda i:-groups[i])
            arc=source,target
            if arc not in {(3,4),(4,3),(1,4),(2,3),(1,2),(2,1)}:
                return
            if source in (3,4):
                if len({x>0 for j,x in zip(old,live) if j==target})>1:
                    return
    value=tuple(sum((1 if x>0 else -1)*LABELS[abs(x)][i] for x in live) for i in range(5))
    return *normalize(value),arc


def groups_ok(edge):
    parent=list(range(6))
    def root(i):
        while parent[i]!=i:
            i=parent[i]
        return i
    ordinary=[]
    for indices in FACES:
        terms=[(k,(-1)**i*edge[k]) for i,k in enumerate(indices) if edge[k]]
        if len(terms)==2:
            (u,x),(v,y)=terms
            ordinary.append((u,v,(x>0)==(y>0)))
        if len(terms)!=3:
            continue
        groups=defaultdict(list)
        for k,x in terms:
            groups[min(4,abs(x))].append((k,x))
        if len(groups)==1:
            repeated=next(iter(groups.values()))
        else:
            target,source=sorted(groups,key=lambda i:-len(groups[i]))
            if source not in (3,4):
                continue
            repeated=groups[target]
        if len({x>0 for k,x in repeated})!=1:
            return False
        for k,x in repeated[1:]:
            parent[root(k)]=root(repeated[0][0])
    pairs=[(tuple(sorted((root(a),root(b)))),bad) for a,b,bad in ordinary]
    if any(a==b and bad for (a,b),bad in pairs):
        return False
    return not any(p==q and (bad or bad2) for (p,bad),(q,bad2) in combinations(pairs,2))


def functional(v):
    a,b,p,j,d=v
    if v==(0,0,0,2,2) or (a==1 and j==2) or v in ((2,0,0,0,0),(3,0,0,0,0)):
        return 2
    if p==1 and abs(j)==2:
        return j//2
    return 0


def run():
    process={q:face(*q) for q in product(range(-5,6),repeat=3)}
    all_types={f[0] for f in process.values() if f}
    four_lists=list(combinations(BASE,4))
    unit_compatible={v for v in all_types if all(abs(det(four+(v,)))!=1 for four in four_lists)}
    assert all(f[0] not in unit_compatible for f in process.values() if f and f[2]==(1,2))
    assert (1,0,0,0,0) not in unit_compatible
    # By repeating the terminal-cut argument with roles reversed, b→a is also physically impossible.
    types=sorted(v for v in unit_compatible if v!=ZERO and not (v[0] and v[1]))
    assert len(types)==23 and set(BASE)<=set(types)
    index={v:i for i,v in enumerate(types)}
    lookup={}
    for q,f in process.items():
        if not f or f[2] in ((1,2),(2,1)):
            continue
        v,sign,arc=f
        if v==ZERO:
            lookup[q]=0
        elif v in index:
            lookup[q]=sign*(1+index[v])

    relations=defaultdict(set)
    counts=Counter()
    for ab,ac,ad,bc,bd,cd in product(range(-5,6),repeat=6):
        f0=lookup.get((bc,bd,cd))
        if f0 is None:continue
        f1=lookup.get((ac,ad,cd))
        if f1 is None:continue
        f2=lookup.get((ab,ad,bd))
        if f2 is None:continue
        f3=lookup.get((ab,ac,bc))
        if f3 is None:continue
        counts['all_faces_allowed']+=1
        if not groups_ok((ab,ac,ad,bc,bd,cd)):continue
        counts['all_local_tests']+=1
        r=[0]*len(types)
        m=0
        for s in (f0,-f1,f2,-f3):
            if s:
                i=abs(s)-1
                m|=1<<i
                r[i]+=1 if s>0 else -1
        if any(r):
            counts['nonzero_relation_assignments']+=1
            relations[normalize(r)[0]].add(m)
    forbidden=normalize(tuple(2 if v==(0,0,0,0,1) else 1 if v==(0,0,0,2,0)
                              else -1 if v==(0,0,0,2,2) else 0 for v in types))[0]
    assert len(relations)==45 and forbidden in relations
    f_values=tuple(map(functional,types))
    for r in relations:
        assert all(sum(k*v[j] for k,v in zip(r,types))==0 for j in range(5))
        assert (sum(k*w for k,w in zip(r,f_values))!=0)==(r==forbidden)

    independent=((0,0,0,0,1),(0,1,0,0,0),(0,0,2,1,0),(0,0,2,-1,0),(1,0,0,0,-1))
    assert set(independent)<=set(BASE) and abs(det(independent))==4
    assert all(functional(v)==0 for v in independent)
    assert (0,0,1,2,1) in BASE and functional((0,0,1,2,1))==1
    return dict(physical_assignments=11**6, counts=counts, coordinate_order=['a','b','p','j','delta'],
                mandatory=BASE, individual_types_before_symmetric_arc_exclusion=sorted(unit_compatible),
                types=types, functional=f_values, forbidden_relation=forbidden,
                independent_zero_types=independent, independent_determinant=det(independent),
                full_relation_and_face_mask_cache=[
                    dict(relation=r, face_masks=sorted(ms)) for r,ms in sorted(relations.items())])


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
