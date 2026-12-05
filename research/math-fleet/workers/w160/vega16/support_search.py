"""Find and replay explicit homomorphisms of induced supports into the Wagner graph."""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from model import ALL,NEIGHBORS,adjacent,vertices

Q=[sum(1<<j for j in range(8) if adjacent(i,j)) for i in range(8)]
compat=[0]*256
for d in range(256):
    for a in vertices(d):compat[d]|=Q[a]


def hom(mask):
    v=list(vertices(mask))
    if not v:return [0]*16
    ns={i:list(vertices(NEIGHBORS[i]&mask)) for i in v}
    first=max(v,key=lambda i:len(ns[i]))
    def helper(dom):
        queue=v.copy()
        while queue:
            i=queue.pop();c=compat[dom[i]]
            for j in ns[i]:
                new=dom[j]&c
                if new==dom[j]:continue
                if not new:return None
                dom[j]=new;queue.append(j)
        cand=[i for i in v if dom[i].bit_count()>1]
        if not cand:
            out=[max(0,d.bit_length()-1) for d in dom]
            assert all(adjacent(out[i],out[j]) for i in v for j in ns[i])
            return out
        i=min(cand,key=lambda i:(dom[i].bit_count(),-len(ns[i]),i))
        for a in vertices(dom[i]):
            dd=dom.copy();dd[i]=1<<a
            out=helper(dd)
            if out is not None:return out
        return None
    d=[255 if i in ns else 0 for i in range(16)]
    d[first]=1
    return helper(d)


def run():
    large=[];tested=0;maximal=[]
    pairs=[(1<<i)|(1<<j) for i,j in ((8,9),(11,12),(9,14),(12,15))]
    good=Counter();bad=Counter()
    for n in range(16,0,-1):
        for vs in combinations(range(16),n):
            mask=sum(1<<i for i in vs)
            if not mask&255 or not all(mask&x for x in pairs):continue
            if any(mask&M==mask for M in large):good[n]+=1;continue
            phi=hom(mask);tested+=1
            if phi is None:bad[n]+=1;continue
            maximal.append({'mask':mask,'phi':phi})
            large.append(mask);good[n]+=1
    return {'tested_by_arc_consistency_and_backtracking':tested,
       'all_patterns_with_a_nonempty_core_and_four_positive_crown_sums':sum(good.values())+sum(bad.values()),
       'covered_by_explicit_homomorphisms':sum(good.values()),
       'remaining_patterns':sum(bad.values()),'covered_by_size':dict(sorted(good.items())),
       'uncovered_by_size':dict(sorted(bad.items())), 'maximal_homomorphic_masks':maximal}


if __name__=='__main__':print(json.dumps(run(),indent=2))
