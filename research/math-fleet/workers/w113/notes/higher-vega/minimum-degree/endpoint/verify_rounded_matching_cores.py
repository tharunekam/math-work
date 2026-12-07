"""Enumerate the fractional perfect matching vertices of the eight witness complements."""
from itertools import combinations
import json

def edges(paths,cycles):
    out=set()
    start=0
    for cycle,sizes in ((False,paths),(True,cycles)):
        for n in sizes:
            seq=list(range(start,start+n))
            for i in range(n-1):out.add((seq[i],seq[i+1]))
            if cycle:out.add((seq[0],seq[-1]))
            start+=n
    assert start==6
    return out

def matchings(rest):
    if not rest:yield [];return
    i,*tail=rest
    for j in tail:
        for mates in matchings([v for v in tail if v!=j]):
            yield [(i,j),*mates]

def cert(name,g):
    pairs=[tuple(x) for x in combinations(range(6),2) if x not in g]
    m=[sorted(z) for z in matchings(list(range(6))) if all(p in pairs for p in z)]
    c=[]
    for tr in combinations(range(6),3):
        if 0 not in tr:continue
        oth=tuple(i for i in range(6) if i not in tr)
        qq=list(combinations(tr,2))+list(combinations(oth,2))
        if all(p in pairs for p in qq):c.append(sorted(qq))
    assert m and all(len(z)==3 for z in m)
    for row,scale in [(z,2) for z in m]+[(z,1) for z in c]:
        assert [sum(scale for p in row if i in p) for i in range(6)]==[2]*6
    return {'shape':name,'landmark_edges':sorted(g),'normal_pair_types':len(pairs),
            'three_pair_matchings':m,'two_disjoint_triangles':c,
            'number_of_extreme_fibres':len(m)+len(c)}

items=[('C6',[],[6]),('P6',[6],[]),('C5+K1',[1],[5]),('C4+K2',[2],[4]),
       ('P5+K1',[1,5],[]),('P4+K2',[2,4],[]),('2P3',[3,3],[]),('C4+2K1',[1,1],[4])]
table=[cert(name,edges(paths,cycles)) for name,paths,cycles in items]
assert [len(table[2][k]) for k in ['three_pair_matchings','two_disjoint_triangles']]==[5,0]
print(json.dumps({'sufficient_total_variation_per_r_over_n':6,'pair_incidence_projection_L1_per_defect':'9/2',
        'eight_shapes':table},indent=2))
