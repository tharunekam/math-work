"""Build and search the complete finite Moews order <=16 source network catalogue.

Every resulting row contains integer coordinates checked against the original
oblong shape, square containment, pairwise separation and area. 'Complete'
refers only to the specified published source list and the supported cut models.
"""
import argparse,gzip,json
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
from urllib.request import urlopen
from balance import build_pool,check_box
from bouwkamp import CODES,DIGEST,decode
from complements import load_catalog
from lift import axis_segments,exact_cover,families

def network_key(w,h,g,axis):
    if axis is None:
        xs=sorted({q for _,x,y,a,b in g for q in (x,x+a)})
        ys=sorted({q for _,x,y,a,b in g for q in (y,y+b)})
        return tuple((xs.index(x),xs.index(x+a),ys.index(y),ys.index(y+b)) for _,x,y,a,b in g)
    X,_=axis_segments(w,g,0,axis==0);Y,_=axis_segments(h,g,1,axis==1)
    return tuple((X[2*i],X[2*i+1],Y[2*i],Y[2*i+1]) for i in range(len(g)))

def shard(cap,index,count,dest):
    raw=urlopen(CODES,timeout=60).read()
    assert sha256(raw).hexdigest()==DIGEST
    rows={};stats=Counter()
    for i,line in enumerate(raw.decode().splitlines(),1):
        if (i-1)%count!=index:continue
        header,code=line.split(':',1)
        order=int(header.split(',')[0].split()[1])
        w,h=map(int,header.split(',')[1].split(' by '))
        import re
        weights=list(map(int,re.findall(r'\d+',code)))
        assert sum(k*k for k in weights)==w*h
        stats['source_networks']+=1
        minarea=order*(order+1)*(order+2)//3
        minuteside=isqrt(minarea-1)+1
        if abs(h-w)*minuteside>sum(weights):
            stats['weighted_strip_eliminated']+=1;continue
        _,_,_,g=decode(line);done=set()
        for axis in (None,0,1):
            key=network_key(w,h,g,axis)
            if key in done:continue
            done.add(key);stats['cut_models']+=1
            for s,labels,boxes in families(w,g,cap,axis):
                m=sum(1<<(k-1) for k in labels)
                if m in rows:continue
                check_box(s,s,boxes)
                # This is an independent signed strip check at the returned
                # geometry, separate from the orientation prefilter.
                assert sum(e[0]*(r[3]-r[4]) for e,r in zip(g,boxes))==(h-w)*s
                rows[m]=(s,i,axis,boxes)
        if stats['source_networks']%500==0:print('checkpoint',dict(stats),len(rows),flush=True)
    stats['verified_inventories']=len(rows)
    with gzip.open(dest,'wt',encoding='utf8') as out:
        for m,(s,i,axis,g) in rows.items():
            print(json.dumps([str(m),s,i,axis,g],separators=(',',':')),file=out)
    print(json.dumps({'index':index,'cap':cap,'counts':stats}),flush=True)

def combine(src,solver,cap,budget):
    pool=build_pool(solver,cap,load_catalog())
    atlas={sum(1<<(k-1) for k in ls):(s,g) for (parent,s,ls),g in pool.items() if not parent and len(set(ls))==len(ls)}
    del pool
    for file in sorted(Path(src).rglob('net*.jsonl.gz')):
        with gzip.open(file,'rt',encoding='utf8') as inp:
            for line in inp:
                mask,s,_,_,g=json.loads(line);m=int(mask)
                if m not in atlas:
                    assert len(g)==m.bit_count() and m==sum(1<<(b[0]-1) for b in g)
                    check_box(s,s,g);atlas[m]=s,g
    print(json.dumps({'cap':cap,'total_inventories':len(atlas)}),flush=True)
    for n in range(39,cap+1):
        if n%4==1:continue
        result,nodes,capped=exact_cover(atlas,n,budget)
        event={'n':n,'nodes':nodes,'capped':capped}
        if result:
            boards=[atlas[m] for m in result]
            assert len(boards)>=2 and sorted(b[0] for _,g in boards for b in g)==list(range(1,n+1))
            for s,g in boards:check_box(s,s,g)
            event['squares']=boards
        print(json.dumps(event),flush=True)
        if result:break

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--index',type=int);p.add_argument('--count',type=int,default=4)
    p.add_argument('--cap',type=int,default=150);p.add_argument('--dest')
    p.add_argument('--src');p.add_argument('--solver');p.add_argument('--nodes',type=int,default=300000)
    a=p.parse_args()
    if a.index is not None:shard(a.cap,a.index,a.count,a.dest)
    else:combine(a.src,a.solver,a.cap,a.nodes)
