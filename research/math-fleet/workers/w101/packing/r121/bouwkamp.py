"""Recover exact oblong tilings from David Moews's squared-rectangle catalogue."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import re
from urllib.request import urlopen
from lift import families,exact_cover
from balance import check_box

CODES = 'https://djm.cc/simple-perfect-rects-to-16.txt'
DIGEST = '99cf302fbdeae3bd74cd2bc264ae906b473bd3478cda6be43b742a5534906cd5'

def decode(line):
    expr=re.fullmatch(r'Order (\d+), (\d+) by (\d+): (.+)',line)
    order,w,h=map(int,expr.groups()[:3])
    groups=re.findall(r'\(([^)]+)\)',expr.group(4))
    floor=[0]*w;placements=[]
    for items in groups:
        sk=[int(n) for n in items.split(',')]
        level=min(floor);x=floor.index(level)
        for k in sk:
            if x+k>w or floor[x:x+k]!=[level]*k or level+k>h:raise ValueError(line)
            placements.append((k,x,level,k,k))
            floor[x:x+k]=[level+k]*k;x+=k
    if floor!=[h]*w or sum(k*k for k,x,y,w,h in placements)!=w*h or len(placements)!=order:
        raise ValueError(line)
    return order,w,h,placements

def generate(max_order,limit,relative_gap=None):
    with urlopen(CODES,timeout=45) as response:raw=response.read()
    assert sha256(raw).hexdigest()==DIGEST
    rows={}; stats=Counter()
    for lineno,line in enumerate(raw.decode().splitlines(),1):
        if int(line.split(',')[0].split()[1])>max_order:continue
        order,w,h,tiles=decode(line)
        if relative_gap is not None and 100*abs(w-h)>relative_gap*min(w,h):continue
        stats[order]+=1
        for s,inv,arr in families(w,tiles,limit):
            bits=sum(1<<(k-1) for k in inv)
            if bits not in rows:
                check_box(s,s,arr);rows[bits]=(s,lineno,arr)
    return rows,stats

if __name__=='__main__':
    opts=argparse.ArgumentParser()
    opts.add_argument('--order',type=int,default=13);opts.add_argument('--limit',type=int,default=100)
    opts.add_argument('--min',type=int,default=39);opts.add_argument('--nodes',type=int,default=50000)
    a=opts.parse_args()
    rows,stats=generate(a.order,a.limit)
    print(json.dumps({'orders':stats,'distinct_valid_inventories':len(rows)}),flush=True)
    for n in range(a.min,a.limit+1):
        if n%4==1:continue
        sol,nodes,cap=exact_cover(rows,n,a.nodes)
        event={'n':n,'nodes':nodes,'exhausted':not cap}
        if sol:
            event['witness']=[rows[mask] for mask in sol]
            seen=sorted(p[0] for _,_,boxes in event['witness'] for p in boxes)
            assert seen==list(range(1,n+1)) and len(sol)>=2
        print(json.dumps(event),flush=True)
