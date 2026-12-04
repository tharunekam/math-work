"""Exact additive exterior-cube characteristic polynomial for the 3+3 resolvent."""
import hashlib
import itertools
import json
from pathlib import Path

COEFF=[10,4,0,-10,10,0,1]
TRIPLES=list(itertools.combinations(range(6),3))


def construct():
    # The companion acts on the power basis (1,u,...,u^5).
    companion=[[int(i==j+1) if j<5 else -COEFF[i] for j in range(6)] for i in range(6)]
    n=len(TRIPLES)
    a=[[0]*n for _ in TRIPLES]
    for j,triple in enumerate(TRIPLES):
        for k,t in enumerate(triple):
            for h in range(6):
                v=companion[h][t]
                if not v:
                    continue
                nw=triple[:k]+(h,)+triple[k+1:]
                if len(set(nw))!=3:
                    continue
                sign=(-1)**sum(x>y for x,y in itertools.combinations(nw,2))
                a[TRIPLES.index(tuple(sorted(nw)))][j]+=sign*v
    # Faddeev-LeVerrier coefficient recurrence in characteristic zero.
    b=[[int(i==j) for j in range(n)] for i in range(n)]
    desc=[1]
    for k in range(1,n+1):
        b=[[sum(a[i][h]*b[h][j] for h in range(n)) for j in range(n)] for i in range(n)]
        tr=sum(b[i][i] for i in range(n))
        assert tr%k==0
        v=-tr//k
        desc.append(v)
        for i in range(n):
            b[i][i]+=v
    assert all(x==0 for row in b for x in row)
    assert all(v==0 for v in desc[1::2])
    return desc[::2]


if __name__=='__main__':
    r=construct()
    print(json.dumps({'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'base_ascending':COEFF,
                       'additive_compound_dimension':20,'resolvent_descending':r},indent=2))
