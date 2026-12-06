"""Check fourth-rank repeats with independent sets of triple-copy destinations."""
from collections import Counter
from itertools import combinations
from math import comb
from check import family
import json


def run(n,t,k,side):
    vertices=range(n)
    parts=(tuple(range(side)),tuple(range(side,n)))
    part={v:i for i,p in enumerate(parts) for v in p}
    base=family(vertices,4,k,3)
    ordinary=0
    counts=Counter()
    accepted=set()
    for e in combinations(range(n*t),4):
        mult=Counter(v//t for v in e)
        shape=tuple(sorted(mult.values(),reverse=True))
        if shape==(1,1,1,1):
            ok=tuple(mult) in base
        elif shape==(2,1,1):
            a,b=[v for v,m in mult.items() if m==1]
            ok=part[a]!=part[b]
        elif shape==(2,2):
            a,b=mult
            ok=part[a]!=part[b]
        elif shape==(3,1):
            a,b=mult
            ok=part[a]==part[b]
        else:
            ok=False
        if ok:
            accepted.add(e)
            counts[shape]+=1
    ab=side*(n-side)
    expect={(1,1,1,1):t**4*len(base),(2,1,1):comb(t,2)*t*t*(n-2)*ab,
            (2,2):comb(t,2)**2*ab,(3,1):comb(t,3)*t*sum(len(p)*(len(p)-1) for p in parts)}
    assert all(counts[s]==n1 for s,n1 in expect.items())
    for s in combinations(range(n*t),k):
        assert any(e not in accepted for e in combinations(s,4))
    return dict(n=n,t=t,k=k,side=side,edges=len(accepted),tests=comb(n*t,k))


def steiner_eight():
    # The fourteen affine planes of F2^3 cover each three-set exactly once.
    pts=range(8)
    planes={q for q in combinations(pts,4) if q[0]^q[1]^q[2]^q[3]==0}
    assert len(planes)==14
    assert all(sum(set(tri)<=set(p) for p in planes)==1 for tri in combinations(pts,3))
    assert all(tuple(i for i in pts if i not in p) in planes for p in planes)
    assert all(any(set(p)<=set(s) for p in planes) for s in combinations(pts,5))
    assert len(list(combinations(pts,5)))//4 == len(planes)
    edges=comb(8,4)-len(planes)
    correction=(12*8-18)*16 + 4*(4*3+4*3)
    assert 32*(24*edges+correction)==21*8**4
    return dict(planes=len(planes),extremal=edges,density_bound='21/32')


if __name__=='__main__':
    case=[run(n,t,k,side) for n,t,k in [(4,4,5),(5,3,5),(6,3,5),(6,3,6)] for side in range(1,n)]
    print(json.dumps(dict(labelled=case,steiner=steiner_eight()),indent=2))
