"""Exact-cover search for multiplier-invariant assignments of transverse triples.

The point labels in F5 are subsequently unrestricted. Each selected row
option contributes its treatment column and the three pairs of its triple.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from transversal import Q,R,PAIRS,orbit,examine

def options(h):
    blocks=orbit(Q)+orbit(R)
    rowidx={row:r for r,row in enumerate(blocks)}
    pairidx={pair:i+26 for i,pair in enumerate(PAIRS)}
    remaining={(r,triple) for r,row in enumerate(blocks) for triple in combinations(row,3)}
    accepted=[]
    while remaining:
        start=min(remaining)
        current=start
        visited=[]
        while current not in visited:
            visited.append(current)
            r,t=current
            current=(rowidx[tuple(sorted(h*x%13 for x in blocks[r]))],
                     tuple(sorted(h*x%13 for x in t)))
        assert current==start
        remaining.difference_update(visited)
        cols=[col for r,t in visited for col in [r]+[pairidx[p] for p in combinations(t,2)]]
        if len(set(cols))==len(cols):
            accepted.append((sum(1<<c for c in cols),visited))
    return blocks,accepted

def scan(h,limit,solve):
    blocks,opts=options(h)
    cols=[[i for i,(mask,unused) in enumerate(opts) if mask>>c&1] for c in range(104)]
    masks=[mask for mask,unused in opts]
    visited=0;answers=0;hist=Counter();ranks=Counter();new=[]
    def dfs(covered,selected):
        nonlocal visited,answers
        visited+=1
        if visited>limit:return
        if covered.bit_count()==104:
            answers+=1
            if solve:
                triples=[None]*26
                for idx in selected:
                    for r,t in opts[idx][1]:triples[r]=t
                result=examine(blocks,triples)
                hist[result['status']]+=1;ranks[result['rank']]+=1
                if result['status']=='verified_design':
                    new.append(dict(triples=triples,result=result))
            return
        best=None
        for c,items in enumerate(cols):
            if covered>>c&1:continue
            possible=[i for i in items if not covered & masks[i]]
            if not possible:return
            if best is None or len(possible)<len(best):best=possible
            if len(best)==1:break
        for i in best:
            dfs(covered|masks[i],selected+[i])
            if visited>limit:return
    dfs(0,[])
    return dict(multiplier=h,options=len(opts),nodes=visited,assignments=answers,
                rank_histogram=ranks,classification=hist,designs=new,
                exhausted=visited<=limit)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--multipliers',default='2,4,3,12');p.add_argument('--limit',type=int,default=2000000);p.add_argument('--solve',action='store_true');a=p.parse_args()
    for h in map(int,a.multipliers.split(',')):
        print(json.dumps(scan(h,a.limit,a.solve)),flush=True)
