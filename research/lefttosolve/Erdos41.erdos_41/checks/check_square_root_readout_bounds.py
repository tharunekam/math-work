"""Exhaustive graph converse and exact samples of the independent-bin comparison sequence."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import json


def census(n):
    at_g={}
    for mask in range(1<<(n*n)):
        rows=[(mask>>(i*n))&((1<<n)-1) for i in range(n)]
        g=max(((a&b).bit_count() for a,b in combinations(rows,2)),default=0)
        deg=[sum((row>>j)&1 for row in rows) for j in range(n)]
        e=sum(deg)
        energy=sum(v*v for v in deg)
        assert energy-e<=g*n*(n-1)
        assert e*e<=n*energy<=n*(e+g*n*(n-1))<=(g+1)*n**3
        at_g[g]=max(e,at_g.get(g,0))
    return dict(n=n,bipartite_graphs=1<<(n*n),max_edges_by_exact_codegree=at_g)


def sample(seed,last):
    rng=Random(seed)
    T=[]
    for j in range(3,last+1):
        M=2**j
        block=[M*M+i*M+M//4+rng.randrange(M//2) for i in range(M)]
        assert all(y-x>=M//2 for x,y in zip(block,block[1:]))
        if T:
            assert block[0]-T[-1]>=M*M//2
        T.extend(block)
    pos=Counter(y-x for x,y in combinations(T,2))
    # After the affine image 5T+1, proper differences are 0 modulo 5,
    # and two-term sums are 2 modulo 5.
    image=[5*x+1 for x in T]
    assert set(v%5 for v in image)=={1}
    assert all((5*t)%5==0 for t in pos)
    return dict(seed=seed,max_block=2**last,points=len(T),distinct_offsets=len(pos),
                maximum_multiplicity=max(pos.values()),
                offset_summaries={H:[sum(pos[t] for t in range(1,H+1)),sum(pos[t]>=2 for t in range(1,H+1))]
                                  for H in (64,128,256,512,1024)})


def main():
    out=Path(__file__).with_name('square-root-readout-bounds-checks.json')
    result=dict(graphs=[census(n) for n in range(1,5)],
                samples=[sample(780341+i,8) for i in range(4)])
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(sum(g['bipartite_graphs'] for g in result['graphs']),sum(a['points'] for a in result['samples']))


if __name__=='__main__':
    main()
