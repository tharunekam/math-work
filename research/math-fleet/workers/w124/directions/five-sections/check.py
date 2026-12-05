"""Verify the materialized incidence tables independently of their construction."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import argparse,json
from pathlib import Path

def rows(p):
    return [tuple(map(int,l.split())) for l in p.read_text().splitlines()]

def check(folder):
    blocks=rows(folder/'directions.txt')
    triples=rows(folder/'ambient-lines.txt')
    sections=json.loads((folder/'sections.json').read_text())
    external=[tuple(sorted(2*abs(d)-1+(d<0) for d in sec)) for sec in sections]
    roots=[tuple(sorted([0]+[p for d in b for p in (2*d-1,2*d)])) for b in blocks]
    assert all(len(set(b))==6 and 1<=min(b)<=max(b)<=66 for b in blocks)
    direction_pairs=[p for b in blocks for p in combinations(sorted(b),2)]
    assert len(direction_pairs)==len(set(direction_pairs))
    assert len(set(roots+external))==len(roots)+len(external)
    assert all(not(set(p)&set(q)) for p,q in combinations(external,2))
    triples=set(triples)
    assert len(triples)==66+20*len(blocks)
    third={}
    for t in triples:
        assert len(t)==3 and tuple(sorted(set(t)))==t and 0<=t[0]<=t[2]<=132
        a,b,c=t
        for x,y,z in [(a,b,c),(a,c,b),(b,c,a)]:
            assert (x,y) not in third
            third[x,y]=z
    hulls=parallel=0
    for members in roots+external:
        points=set(members)
        local={t for t in combinations(sorted(points),3) if t in triples}
        assert len(points)==13 and len(local)==26
        for u,v in combinations(sorted(points),2):
            assert third[u,v] in points
        for triangle in combinations(sorted(points),3):
            if triangle in local:continue
            reached=set(triangle)
            while True:
                larger=reached|{third[u,v] for u,v in combinations(sorted(reached),2)}
                if reached==larger:break
                reached=larger
            assert reached==points
            hulls+=1
        for l in local:
            for p in points-set(l):
                assert sum(p in row and not(set(l)&set(row)) for row in local)==3
                parallel+=1
    projection_sets={tuple(sorted(abs(x) for x in sec)) for sec in sections}
    mid=Counter()
    for b in blocks:
        mult=0
        for p in projection_sets:
            size=len(set(b)&set(p))
            assert size in (0,1,3)
            mult+=size==3
        mid[mult]+=1
    expected = {tuple(range(1+13*i,14+13*i)) for i in range(len(projection_sets))}
    assert projection_sets==expected and len(projection_sets) in (4,5)
    assert sum(66 in b for b in blocks)==13
    assert len(third)==3*len(triples)
    result=dict(direction_blocks=len(blocks),distinct_projections=len(projection_sets),signed_planes=len(external),
                pairwise_disjoint=True,ambient_lines=len(triples),covered_pairs=len(third),
                missing_pairs=8778-len(third),closed_planes=len(roots+external),
                noncollinear_triangle_hulls=hulls,parallel_counts=parallel,
                secant_multiplicities=dict(sorted(mid.items())),
                source_hashes={p.name:sha256(p.read_bytes()).hexdigest() for p in [folder/n for n in
                ['directions.txt','sections.json','ambient-lines.txt']]})
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('folder',type=Path);a=p.parse_args()
    print(json.dumps(check(a.folder),indent=2))
