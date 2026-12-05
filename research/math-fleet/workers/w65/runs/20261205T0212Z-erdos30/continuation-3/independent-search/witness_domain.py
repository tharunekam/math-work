"""Exact unconditional comparison on the 14-point witness's fixed chart windows and phases."""
from itertools import product
from functools import lru_cache
from math import gcd
from pathlib import Path
import json
from search import bose,sidon

def run():
    root=Path(__file__).parent
    result=json.loads((root/'cover.json').read_text())
    q=result['q'];V=q*q-1;N=144;W=36
    D=bose(q)
    grouped={}
    for u in range(1,V):
        if gcd(u,V)>1:continue
        # Include all units in a translation/reflection-equivalence class
        # at their actual phases, even when Frobenius shifts the raw labels.
        E=[u*x%V for x in D]
        key=min(tuple(sorted((s*(x-y))%V for x in E)) for s in (1,-1) for y in E)
        grouped.setdefault(key,[]).append(u)
    charts=result['charts']
    masks={}
    for units in grouped.values():
        for u in units:
            row=[]
            for c in charts:
                a,t=c['window'],c['phase']
                T={(u*d+t)%V for d in D}
                row.append(sum(1<<x for x in range(a,min(a+W,N)) if x%V in T))
            masks[u]=row
    def bits(xs):
        while xs:
            b=xs&-xs;yield b.bit_length()-1;xs-=b
    def optimize(groups,initial):
        best=initial
        best_units=None
        tested=0
        unique=0
        def survive(pool,cut):
            if pool.bit_count()<=cut:
                return 0
            for d in range(1,N):
                starts=pool&(pool>>d)
                if starts&(starts-1):
                    a=starts&-starts
                    b=(starts-a)&-(starts-a)
                    bad=(a|b)|((a|b)<<d)
                    while bad:
                        item=bad&-bad;bad-=item
                        ans=survive(pool^item,cut)
                        if ans:return ans
                    return 0
            return pool
        for group in groups:
            rows=[{masks[u][j]:u for u in group} for j in range(4)]
            tested+=len(group)**4
            left={}
            for x,y in product(rows[0],rows[1]):left.setdefault(x|y,(rows[0][x],rows[1][y]))
            right={}
            for x,y in product(rows[2],rows[3]):right.setdefault(x|y,(rows[2][x],rows[3][y]))
            rlist=sorted(right,key=int.bit_count,reverse=True)
            for x in left:
                for y in rlist:
                    if x.bit_count()+y.bit_count()<=best.bit_count():break
                    pool=x|y
                    if pool.bit_count()<=best.bit_count():continue
                    unique+=1
                    while True:
                        ans=survive(pool,best.bit_count())
                        if not ans:break
                        best,best_units=ans,list(left[x]+right[y])
        return dict(count=best.bit_count(),marks=list(bits(best)),units=best_units,unreduced_unit_choices=tested,
                    multisets_passing_cardinality_filter=unique)
    common=optimize(grouped.values(),0)
    initial=sum(1<<x for x in result['source'])
    independent=optimize([list(masks)],initial)
    if independent['units'] is None:independent['units']=[c['unit']*c['sign']%V for c in charts]
    for data in (common,independent):
        assert sidon(data['marks'])
        support=0
        for j,u in enumerate(data['units']):support|=masks[u][j]
        assert all(support>>x&1 for x in data['marks'])
    return dict(m=6,field=q,period=V,windows=[c['window'] for c in charts],
                phases=[c['phase'] for c in charts],target_sites=N,field_labels=D,
                unit_classes=list(grouped.values()),common=common,independent=independent)

if __name__=='__main__':print(json.dumps(run(),indent=2))
