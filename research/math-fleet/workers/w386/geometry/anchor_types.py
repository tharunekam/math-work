"""Enumerate the geometric restrictions on one, two or three points around a fixed four-cup."""
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import json,sys,time

@lru_cache(None)
def finite_orders(outside,left):
    n=4+outside; ranks=list(range(n)); triples=list(combinations(ranks,3)); ids={t:1<<i for i,t in enumerate(triples)}; anchor=range(left,left+4); clauses=set()
    def exclude(positive,negative):
        on=sum({ids[tuple(sorted(t))] for t in positive});off=sum({ids[tuple(sorted(t))] for t in negative});
        if not on&off:clauses.add((on,off))
    def chain(verts):return [tuple(verts[j:j+3]) for j in range(len(verts)-2)]
    for v in combinations(ranks,4):
        for x,y,z in combinations(combinations(v,3),3):exclude([x,z],[y]);exclude([y],[x,z])
    for v in combinations(ranks,5):exclude(chain(v),[])
    for v in combinations(ranks,6):exclude([],chain(v))
    for a,b in combinations(ranks,2):
        interior=range(a+1,b)
        for t,f in ((4,4),(3,5)):
            for x,y in product(combinations(interior,t-2),combinations(interior,f-2)):
                exclude(chain((a,*x,b)),chain((a,*y,b)))
    ats=list(combinations(anchor,3));on=sum(ids[t] for t in ats);off=0
    def go(pos,neg,remaining):
        while True:
            changed=False;buckets=[];fo=ff=0
            for a,b in remaining:
                if a&neg or b&pos:continue
                u=(a|b)&~(pos|neg)
                if not u:return
                if u&(u-1)==0:
                    if a&u:ff|=u
                    else:fo|=u
                else:buckets.append((a,b))
            if fo&ff:return
            if fo or ff:pos|=fo;neg|=ff;remaining=buckets;continue
            break
        u=(1<<len(triples))-1-(pos|neg)
        if not u:yield pos;return
        bit=u&-u
        yield from go(pos|bit,neg,buckets);yield from go(pos,neg|bit,buckets)
    models=list(go(on,off,sorted(clauses))); return ids,models

def projected(outside,left):
    anchors=tuple(range(left,left+4)); extra=tuple(range(left))+tuple(range(left+4,4+outside));ids,models=finite_orders(outside,left)
    take=lambda m,keys:sum(1<<i for i,k in enumerate(keys) if m&ids[tuple(sorted(k))]); pt=lambda m,x:take(m,[(x,*ab) for ab in combinations(anchors,2)]);pair=lambda m,x,y:take(m,[(x,y,a) for a in anchors]);
    def entry(m):return tuple(pt(m,x) for x in extra),tuple(pair(m,x,y) for x,y in combinations(extra,2)),(take(m,[extra]) if outside==3 else None)
    return sorted(set(map(entry,models)))

if __name__=='__main__':
    ans={}
    for k in (1,2,3):
        for left in range(k+1):
            t=time.monotonic();rows=projected(k,left);parts=len(set(z for z,p,b in rows));pairs=len(set((z,p) for z,p,b in rows));pr=len(set((z,b) for z,p,b in rows));print(k,left,len(rows),'color_only',pr,'point_types',parts,'pairs',pairs,'seconds',round(time.monotonic()-t,2),flush=True);ans[f'{k},{left}']=rows
    Path(__file__).with_name('anchor-types.json').write_text(json.dumps(ans,separators=(',',':'))+'\n')
