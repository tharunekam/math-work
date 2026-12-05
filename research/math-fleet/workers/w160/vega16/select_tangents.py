"""Select a compact set of exact linear templates from reproducible sample points."""
import json
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import numpy as np
from discover_pairs import sample_weights
from independent_pairs import maximal_sets
from model import ALL, NEIGHBORS,vertices
from linear_cover_search import GRID


def samples(size,seed):
    _,ws=sample_weights(size,seed)
    # Close to each sampled vertex in a direction preserving the base inequalities.
    rng=np.random.default_rng(seed)
    counts=len(ws)
    for i in range(counts):
        q=ws[int(rng.integers(counts))]
        ws.append(tuple((99*a+b)/100 for a,b in zip(ws[i],q)))
    return ws


def choose(ws):
    N=len(ws);w=np.array(ws,dtype=float)
    eps=1e-10
    @cache
    def mass(mask):return sum((w[:,j] for j in vertices(mask)),np.zeros(N))
    def pack(v):return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')
    maximals=maximal_sets()
    pool={}
    for I in maximals:
        r=.5-mass(I)
        seen=set()
        for J in maximals:
            b=J&~I
            sub=b
            while sub:
                seen.add(sub);sub=(sub-1)&b
        for k,z in enumerate(GRID):
            zz=float(z)
            limit=2*zz-50*zz*zz*r
            cheap={j:pack(mass(NEIGHBORS[j]&I)<=limit+eps) for j in vertices(ALL^I)}
            for b in seen:
                covered=pack(mass(b)>=r-eps)
                for j in vertices(b):covered&=cheap[j]
                if covered and covered not in pool:
                    pool[covered]=(I,b,k)
    remaining=(1<<N)-1
    answer=[]
    while remaining:
        v=max(pool,key=lambda k:(k&remaining).bit_count())
        covered=v&remaining
        if not covered:break
        answer.append(pool[v])
        remaining^=covered
    excluded=list(vertices(remaining))
    return answer,excluded,len(pool)


def exact_check(ws,ts):
    counts=0;worst=[]
    for w in ws:
        @cache
        def m(mask):return sum(w[j] for j in vertices(mask))
        ok=False
        for I,B,k in ts:
            r=F(1,2)-m(I)
            if m(B)<r:continue
            z=GRID[k];cap=2*z-50*z*z*r
            if all(m(NEIGHBORS[j]&I)<=cap for j in vertices(B)):
                ok=True;break
        counts+=ok
        if not ok and len(worst)<8:worst.append(list(map(str,w)))
    return counts,worst


if __name__=='__main__':
    ws=samples(1000,160)
    ts,miss,pool=choose(ws)
    n,bad=exact_check(ws,ts)
    print(json.dumps({'samples':len(ws),'candidate_coverage_classes':pool,
        'templates':ts,'exact_covered':n,'uncovered_examples':bad},indent=2))
