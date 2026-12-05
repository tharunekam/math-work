"""Exact rigid translations of arbitrary subsets of affine cyclic crops."""
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys


def sidon(marks):
    ds=[abs(x-y) for x,y in combinations(marks,2)]
    return 0 not in ds and len(set(ds))==len(ds)


def affine(parent,m):
    seen={}
    for u in range(1,m):
        if gcd(u,m)!=1:
            continue
        for x in parent:
            a=tuple(sorted((u*(y-x))%m for y in parent))
            if a<=tuple(a[-1]-v for v in reversed(a)):
                seen.setdefault(a,(u,x))
    return sorted(seen.items(),key=lambda r:(r[0][-1],r[0]))


def better(a,limit):
    span=a[-1]
    ordered=sorted(a[1:-1],key=lambda x:min(x,span-x))
    def place(original,chosen,used,lo,hi):
        if not original:
            return chosen
        x=original[0]
        for y in (x,x+t):
            l=min(lo,y); h=max(hi,y)
            if h-l>limit:
                continue
            ds=[abs(y-z) for _,z in chosen]
            if 0 in ds or len(set(ds))!=len(ds) or any(d in used for d in ds):
                continue
            ans=place(original[1:],chosen+[(x,y)],used.union(ds),l,h)
            if ans is not None:
                return ans
        return None
    for t in range(max(1,span-limit),span+limit+1):
        if t==span:
            continue
        hit=place(ordered,[(0,t),(span,span)],{abs(span-t)},min(t,span),max(t,span))
        if hit:
            return t,hit
    return None


def run(row):
    parent=row['parent']; m=row['modulus']
    cases=affine(parent,m); best=baseline=cases[0][0][-1]
    assert baseline==row['exact_best_affine_crop_span']
    witnesses=[]
    for a,(u,anchor) in cases:
        while True:
            hit=better(a,best-1)
            if not hit:
                break
            t,pairs=hit
            moved=sorted(x for x,y in pairs if x!=y)
            shifted=sorted(y for x,y in pairs)
            offset=shifted[0]
            ruler=[v-offset for v in shifted]
            assert sidon(ruler) and len(ruler)==len(a) and ruler[-1]<best
            best=ruler[-1]
            witnesses.append(dict(unit=u,anchor_parent_element=anchor,input=a,translation=t,moved=moved,origin=offset,output=ruler))
    return dict(q=row['q'],modulus=m,parent=parent,affine_crops_up_to_reversal=len(cases),
                best_full_affine_crop_span=baseline,best_two_piece_span=best,improving_witnesses=witnesses)


if __name__=='__main__':
    work=Path(__file__).parent
    rows=json.loads((work/'parents.json').read_text())
    targets={int(x) for x in sys.argv[1:]}
    for row in rows:
        if targets and row['q'] not in targets:
            continue
        out=run(row)
        print(out['q'],out['best_full_affine_crop_span'],out['best_two_piece_span'],flush=True)
        (work/('slide-'+str(row['q'])+'.json')).write_text(json.dumps(out,indent=2)+'\n')
