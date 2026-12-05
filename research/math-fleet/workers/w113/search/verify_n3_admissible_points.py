"""Replay actual admissible Vega weights and sparse halves for each pending N3 path.

The integer point in a path establishes existential feasibility. The selected
half proves the desired inequality at that point. Universal coverage of a
path requires a separate regional certificate.
"""
import itertools
import json
import lzma
import sys
import hashlib
from pathlib import Path
from collections import Counter

def adj(i,j):
    if i>j: return adj(j,i)
    if j<5: return (j-i)%5 in (2,3)
    if i<5:
        t=j-5
        return (t in (0,3) and i<2 or t in (1,4) and 2<=i<4 or t in (2,5) and i==4)
    t,u=i-5,j-5
    return (u<6 and (u-t)%6 in (1,5) or u==6 and t in (0,2,4) or
            u==7 and t in (1,3,5,6))

def data(f):return json.loads(lzma.decompress(Path(f).read_bytes()))

def verify(source, points, templates):
    assert hashlib.sha256(Path(source).read_bytes()).hexdigest()=='6d89342a15ecf31079f1bddc5b3c8584bcb619775082f546b9cccfd5e9b75dab'
    assert hashlib.sha256(Path(points).read_bytes()).hexdigest()=='47a85edc3a162204b5e08528f50574978fdbde3fe1dd0a42c4713cea7417676a'
    source, points, templates=data(source),data(points)['cases'],data(templates)
    assert set(points)==set(templates)==set(source['pending']) and len(points)==1776
    verts=range(13)
    edges=[e for e in itertools.combinations(verts,2) if adj(*e)]
    subsets=[frozenset(i for i in verts if m>>i&1) for m in range(8192)]
    ind=[s for s in subsets if all(not adj(i,j) for i,j in itertools.combinations(s,2))]
    max_ind=[s for s in ind if not any(s<t for t in ind)]
    assert len(edges)==28 and len(max_ind)==21
    policies=Counter(); min_slack=None
    for path,d in points.items():
        x=d['point']; assert all(type(t) is int and t>=0 for t in x) and len(x)==13
        mass=lambda S:sum(x[i] for i in S)
        W=sum(x);assert W>0 and x[4]>0 and x[6]<=x[5] and x[9]<=x[8]<=x[5]
        assert 2*sum(x[:5])<=W and 5*max(map(mass,max_ind))<2*W
        assert max(mass(p) for p in [(0,1),(0,4),(1,2),(2,3),(3,4)])*50<11*W
        assert min(mass(s) for s in [subsets[3500],subsets[5548]])*2>W
        assert 25*(2*sum(x[i]*x[j] for i,j in edges))>4*W*W
        for h,b in enumerate(path):
            row=source['nodes'][path[:h]]
            assert row['kind']=='split'
            v=2*mass(subsets[row['mask']])-W
            assert (v>=0 if b=='1' else v<0)
        mask,pivot=templates[path];s=[2*y if i in subsets[mask] else 0 for i,y in enumerate(x)]
        if pivot<13:
            assert pivot not in subsets[mask]
            s[pivot]=W-sum(s)
        assert all(0<=t<=2*y for t,y in zip(s,x)) and sum(s)==W
        slack=4*W*W-50*sum(s[i]*s[j] for i,j in edges);assert slack>=0
        policies[mask,pivot]+=1
        if min_slack is None or slack<min_slack:min_slack=slack
    return dict(admissible_points=len(points),sparse_halves=len(templates),common_endpoint_policies=len(policies),minimum_integer_inequality_slack=min_slack,original_pending_paths=len(source['pending']),already_closed_original_leaves=sum(n['kind']=='endpoint_mixture' for n in source['nodes'].values()))
if __name__=='__main__':print(json.dumps(verify(*sys.argv[1:]),sort_keys=True))
