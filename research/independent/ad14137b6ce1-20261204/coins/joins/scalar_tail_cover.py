"""Bound integer balanced failures by covering the possible maximizing scalar prices."""
from bisect import bisect_left
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from itertools import groupby
import argparse
import json
from build_scalar_tables import HEIGHTS, widths_for


def observations(tables):
    by_width={}
    for path in tables.glob('*.tsv'):
        a,d=map(int,path.stem.split('_'))
        with path.open() as f:
            for raw_w,grp in groupby(f,key=lambda line:line.split('\t',1)[0]):
                w=int(raw_w)
                obs=[(int(rec[1]),int(rec[2],16)) for rec in (line.split() for line in grp)]
                assert sum(count for _,count in obs)==1<<w
                by_width.setdefault(w,[]).append((a,d,obs))
    return by_width


def cover(w,m,prices):
    start=F(m,w)
    end=1-F(m-1,w-1)
    assert start<end and m>1
    candidates={}
    for a,d,obs in prices:
        remaining=1<<w
        # Between consecutive occupied costs use the lowest threshold with
        # the same exact tail. This covers a larger theta interval.
        prev=0
        for value,count in obs+[(d*m+1,0)]:
            k=prev+1
            if k>d*m:break
            if k>=max(1,(m-12)*d):
                # A rational strictly greater than k-1 suffices because
                # the observed scaled costs are integers.
                t=F(1024*k-1023,1024)
                left=max(start,0 if t<=d else 1-F((m-1)*(d-a),t-d))
                right=min(end,F(a*m,t))
                if left<=right and left<end and right>start:
                    key=(left,right)
                    row=(remaining,a,d,k)
                    if key not in candidates or row<candidates[key]:candidates[key]=row
            remaining-=count
            prev=value
    items=sorted(((R,L,row) for (L,R),row in candidates.items()))
    xs=sorted({start,end,*[R for R,_,_ in items]})
    tree=[None]*(len(xs)+1)
    def update(x,data):
        i=len(xs)-bisect_left(xs,x)
        while i<len(tree):
            v=tree[i]
            if v is None or data<v:tree[i]=data
            i+=i&-i
    def query(x):
        i=len(xs)-bisect_left(xs,x);best=None
        while i:
            v=tree[i]
            if v is not None and (best is None or v<best):best=v
            i-=i&-i
        return best
    update(start,(0,-1));pred={}
    for idx,(R,L,(cost,a,d,k)) in enumerate(items):
        best=query(L)
        if best is None:continue
        pred[idx]=best[1]
        update(R,(best[0]+cost,idx))
    sol=query(end)
    assert sol is not None
    path=[];v=sol[1]
    while v!=-1:
        R,L,(cost,a,d,k)=items[v]
        path.append({'a':a,'d':d,'scaled_cost_at_least':k,'event_words':str(cost),
                     'covers':[str(L),str(R)]})
        v=pred[v]
    path.reverse()
    assert path[0]['covers'][0]==str(start) and path[-1]['covers'][1]==str(end)
    assert all(F(x['covers'][1])>=F(y['covers'][0]) for x,y in zip(path,path[1:]))
    return {'height':m+1,'budget':m,'width':w,'bad_upper':str(min(1<<w,sol[0])),
            'raw_union':str(sol[0]),'price_cover':path}


def main():
    p=argparse.ArgumentParser();p.add_argument('tables',type=Path)
    p.add_argument('output',type=Path)
    args=p.parse_args();data=observations(args.tables)
    rows=[]
    for h in HEIGHTS:
        for w in widths_for(h):
            r=cover(w,h-1,data[w]);rows.append(r)
            if w==(41*h)//10:
                print(h,w,r['bad_upper'],len(r['price_cover']),flush=True)
    src=Path(__file__).with_name('scalar_price_distribution.cpp')
    out={'scope':'upper bounds via exact rational-price score tails and the sharp splice',
         'distribution_source_sha256':sha256(src.read_bytes()).hexdigest(),
         'cover_source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
         'rows':rows}
    args.output.write_text(json.dumps(out,indent=1)+'\n')


if __name__=='__main__':main()
