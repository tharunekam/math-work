"""Two finite simplicial gadgets protect arbitrarily many interacting labels at every apex."""
from itertools import combinations
from collections import defaultdict
import json
from sympy import Matrix


def edge(x,y):
    return tuple(sorted((x,y)))


def triangle(x,y,z):
    return tuple(sorted((x,y,z)))


def gadget(k,offset):
    a,b,c,d,e=range(offset,offset+5)
    variables={edge(a,b):0,edge(a,c):0,edge(b,c):0,edge(a,d):0,edge(b,e):0}
    faces={triangle(a,b,d),triangle(a,c,d),triangle(a,b,e),triangle(b,c,e),triangle(a,b,c)}
    u,v=a,b
    fresh=offset+5
    for parent in range(k-1):
        x,y=fresh,fresh+1
        fresh+=2
        variables[edge(u,x)]=parent
        variables[edge(u,y)]=parent
        variables[edge(x,y)]=parent+1
        faces.update([triangle(u,v,x),triangle(u,v,y),triangle(u,x,y)])
        u,v=x,y
    return tuple(range(offset,fresh)),variables,faces


def subfaces(t):
    return set(combinations(t,len(t)-1))


def square_det(faces,variables):
    rows=sorted(variables)
    columns=sorted(faces)
    assert len(rows)==len(columns)
    matrix=Matrix([[(-1)**next(i for i in range(3) if f[:i]+f[i+1:]==e)
                    if e in subfaces(f) else 0 for f in columns] for e in rows])
    return int(matrix.det())


def components(nodes,edges):
    groups={x:x for x in nodes}
    def root(x):
        while x!=groups[x]:
            x=groups[x]
        return x
    for x,y in edges:
        groups[root(x)]=root(y)
    return {x:root(x) for x in nodes}


def apex_chart(all_vertices,triangles,tets,apex):
    surviving={e for e in combinations((v for v in all_vertices if v!=apex),2)
               if triangle(*e,apex) not in triangles}
    faces=[subfaces(t) for t in triangles if apex not in t and tuple(sorted((*t,apex))) not in tets]
    while True:
        restricted=[tuple(surviving & f) for f in faces]
        comp=components(surviving,(r for r in restricted if len(r)==2))
        anchored={comp[r[0]] for r in restricted if len(r)==1}
        if not anchored:
            break
        surviving={e for e in surviving if comp[e] not in anchored}
    labels=set(comp.values())
    interactions=components(labels,(c for r in restricted for c in combinations({comp[e] for e in r},2)))
    return comp,interactions


def run(k):
    u,ru,fu=gadget(k,0)
    v,rv,fv=gadget(k,len(u))
    verts=u+v
    z=len(verts)
    red=set(ru)|set(rv)
    allowed=set(combinations(verts,2))-red
    clique_tris={t for t in combinations(verts,3) if subfaces(t)<=allowed}
    cone_tris={triangle(*e,z) for e in allowed}
    tets={tuple((*t,z)) for t in clique_tris}
    triangles=clique_tris|cone_tris|fu|fv
    det=square_det(fu,ru)
    assert abs(det)==abs(square_det(fv,rv))==1
    minimum=None
    for apex in (*verts,z):
        comp,interactions=apex_chart((*verts,z),triangles,tets,apex)
        protected=rv if apex in u else ru
        buckets=defaultdict(set)
        for e,label in protected.items():
            buckets[label].add(comp[e])
        assert len(buckets)==k and all(len(s)==1 for s in buckets.values())
        actual={next(iter(s)) for s in buckets.values()}
        assert len(actual)==k and len({interactions[i] for i in actual})==1
        biggest=max(sum(interactions[j]==i for j in interactions) for i in set(interactions.values()))
        minimum=biggest if minimum is None else min(minimum,biggest)
    return dict(k=k,vertices=len(verts)+1,edges=len(allowed)+len(verts)+len(red),
                triangles=len(triangles),tetrahedra=len(tets),relative_gadget_det=det,
                apex_charts_checked=len(verts)+1,minimum_over_apices_of_largest_interaction_group=minimum)


if __name__=='__main__':
    print(json.dumps([run(k) for k in (4,5,6)],indent=2))
