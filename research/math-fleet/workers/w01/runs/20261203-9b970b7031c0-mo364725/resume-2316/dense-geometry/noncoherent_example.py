"""A genuine simplicial acyclic chart in which all fivefold exceptions form one projective plane."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import json


def bipyramid(n):
    return [tuple(sorted((tip,i,(i+1)%n))) for tip in (n,n+1) for i in range(n)]


def antipodal(face,n):
    def a(v):
        if v<n:
            return (v+n//2)%n
        return n+1 if v==n else n
    return tuple(sorted(map(a,face)))


def quotient(n):
    def orbit(face):
        return min(face,antipodal(face,n))
    return {tuple(sorted((orbit((a,)),orbit(tuple(sorted((a,b)))),orbit(t))))
            for t in bipyramid(n) for a,b,c in permutations(t)}


def faces(ts):
    return {u for t in ts for i in range(1,4) for u in combinations(t,i)}


def run():
    source, target = quotient(30),quotient(6)
    sf,tf = faces(source),faces(target)
    def image(v):
        w=tuple(sorted(x%6 if x<30 else 6+x-30 for x in v))
        return min(w,antipodal(w,6))
    l={t:i for i,t in enumerate(sorted(tf,key=lambda t:(len(t),t)))}
    u={t:i+len(l) for i,t in enumerate(sorted(sf,key=lambda t:(len(t),t)))}
    apex=len(l)+len(u)
    tets=set()
    for t in source:
        for a,b,c in permutations(t):
            flags=[(a,),tuple(sorted((a,b))),t]
            upper=[u[v] for v in flags]
            lower=[l[tuple(sorted(map(image,v)))] for v in flags]
            for i in range(3):
                tets.add(tuple(sorted(lower[:i+1]+upper[i:])))
            tets.add(tuple(sorted(upper+[apex])))
    assert len(tets)==24*len(source)
    adjacency=defaultdict(list)
    triangle=defaultdict(list)
    for t in tets:
        for i in range(4):
            triangle[t[:i]+t[i+1:]].append((t,(-1)**i))
    for terms in triangle.values():
        if len(terms)==2:
            (t,a),(s,b)=terms
            adjacency[t].append((s,-a*b))
            adjacency[s].append((t,-a*b))
    start=min(tets)
    sign,todo,negative={start:1},[start],False
    while todo:
        t=todo.pop()
        for s,c in sorted(adjacency[t]):
            if s in sign:
                negative|=sign[s]!=sign[t]*c
            else:
                sign[s]=sign[t]*c
                todo.append(s)
    assert negative and len(sign)==len(tets)
    target_faces=set()
    for t in target:
        for a,b,c in permutations(t):
            target_faces.add(tuple(sorted((l[(a,)],l[tuple(sorted((a,b)))],l[t]))))
    assert {h for h,ts in triangle.items() if len(ts)!=2}==target_faces
    assert all(len(triangle[h])==5 for h in target_faces)
    unit_row=min(h for h in target_faces if abs(sum(sign[t]*a for t,a in triangle[h]))==1)
    ec=Counter(e for h in target_faces for e in combinations(h,2))
    assert set(ec.values())=={2}
    return dict(source_projective_triangles=len(source),target_projective_triangles=len(target),
                top_tetrahedra=len(tets),anchored_components=0,coherent_components=0,
                noncoherent_components=1,
                degree_histogram=dict(sorted(Counter(map(len,triangle.values())).items())),
                exceptional_subcomplex="entire subdivided target RP2",
                exceptional_edge_components=1,
                actual_unit_minor_tree="signed ordinary first-discovery tree in code",
                actual_unit_branch_row=unit_row,
                actual_unit_branch_sum=sum(sign[t]*a for t,a in triangle[unit_row]),
                target_mod2_cycle="sum of all exceptional triangles")


if __name__=='__main__':
    print(json.dumps(run(),indent=2))
