"""Exact cubic moments and orthogonal-coordinate compression in the binary model."""
from itertools import combinations_with_replacement, product
from math import prod
import json


def audit(d):
    q = 1 << d
    vs = range(1,q)
    samples = {v:tuple(0 if (v&t).bit_count()%2 == 0 else 2 for t in range(q)) for v in vs}
    moments = {}
    for u,v,w in combinations_with_replacement(vs,3):
        gauss = 6 if u==w else 2 if u==v or v==w else 1
        actual = sum(a*b*c for a,b,c in zip(samples[u],samples[v],samples[w]))
        want = 4 if u==w else 2 if u==v or v==w else int(u^v^w != 0)
        assert actual==q*want and actual<=gauss*q
        moments[(u,v,w)] = gauss-actual//q
    for w in vs:
        for u in vs:
            for v in vs:
                actual = sum(x*(y-1)*(z-1) for x,y,z in zip(samples[w],samples[u],samples[v]))
                bound = int(u==v)*(1+2*int(u==w))
                defect = moments[tuple(sorted((u,v,w)))]
                assert q*defect == q*bound-actual
                if u!=w and v!=w:
                    assert defect==int(v==u^w)
    return dict(dimension=d,coordinates=q-1,cubicProfiles=len(moments),weightedGramEntries=(q-1)**3)


if __name__ == '__main__':
    print(json.dumps([audit(d) for d in range(2,6)], indent=2))
