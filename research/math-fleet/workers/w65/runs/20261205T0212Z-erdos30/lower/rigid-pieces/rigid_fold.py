"""Exhaust a single partial reflection x -> t-x on either piece of every affine cut."""
from pathlib import Path
import json
import sys
from rigid_slide import affine,sidon


def improvement(a,limit):
    span=a[-1]
    ordered=sorted(a[1:-1],key=lambda x:min(x,span-x))
    def place(i,chosen,used,lo,hi):
        if i==len(ordered):
            return chosen
        x=ordered[i]
        for y in dict.fromkeys((x,t-x)):
            l=min(lo,y);h=max(hi,y)
            if h-l>limit:
                continue
            ds=[abs(y-z) for _,z in chosen]
            if 0 in ds or len(set(ds))!=len(ds) or not used.isdisjoint(ds):
                continue
            hit=place(i+1,chosen+[(x,y)],used.union(ds),l,h)
            if hit is not None:
                return hit
        return None
    # Global reflection about t/2 exchanges the moving and fixed pieces.
    # Thus 0 can stay fixed and the old maximum must move when shortening.
    for t in range(span-limit,span+limit+1):
        if t==span:
            continue
        y=t-span
        hit=place(0,[(0,0),(span,y)],{abs(y)},min(0,y),max(0,y))
        if hit is not None:
            return t,hit
    return None


def run(row):
    p=row['parent'];m=row['modulus'];crops=affine(p,m)
    best=baseline=crops[0][0][-1]
    witnesses=[]
    for a,(u,anchor) in crops:
        while True:
            hit=improvement(a,best-1)
            if not hit:
                break
            t,pairs=hit
            folded=sorted(x for x,y in pairs if x!=y)
            out=sorted(y for _,y in pairs);offset=out[0];out=[y-offset for y in out]
            assert sidon(out) and len(out)==len(a) and out[-1]<best
            best=out[-1]
            witnesses.append(dict(unit=u,anchor_parent_element=anchor,input=a,reflection_constant=t,moved=folded,origin=offset,output=out))
    return dict(q=row['q'],modulus=m,parent=p,affine_crops_up_to_reversal=len(crops),
                best_full_affine_crop_span=baseline,best_partial_reflection_span=best,improving_witnesses=witnesses)


if __name__=='__main__':
    root=Path(__file__).parent
    rows=json.loads((root/'parents.json').read_text())
    targets={int(x) for x in sys.argv[1:]}
    for row in rows:
        if targets and row['q'] not in targets:
            continue
        out=run(row)
        print(out['q'],out['best_full_affine_crop_span'],out['best_partial_reflection_span'],flush=True)
        (root/('fold-'+str(row['q'])+'.json')).write_text(json.dumps(out,indent=2)+'\n')
