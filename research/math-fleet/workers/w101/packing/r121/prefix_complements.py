"""Try exact prescribed complements on published prefix-dissection networks."""
from collections import Counter,defaultdict
from itertools import chain
from math import isqrt
from pathlib import Path
import argparse,json
from balance import build_pool,check_box
from complements import load_catalog
from joint_networks import prepare,ranges,interval_match,check_boards
from pinwheels import compositions

def anchor_pairs(groups, slots,area):
    # Each key records exact inventory cardinality and the side of a verified
    # square. The integer area equation indexes all one- and two-square anchors.
    q=isqrt(area)
    if q*q==area:
        for r in groups.get((slots,q),[]):yield (r,)
    for (k,a),rr in groups.items():
        if k>=slots or a*a>=area:continue
        b=isqrt(area-a*a)
        if b*b+a*a!=area or (k,a)>(slots-k,b):continue
        zz=groups.get((slots-k,b),[])
        for i,u in enumerate(rr):
            for v in (zz[i+1:] if (k,a)==(slots-k,b) else zz):
                if not u&v:yield u,v

def try_complements(solver,cap,ms,max_models,cout):
    data=json.loads(Path(__file__).with_name('prefix-dissection-data.json').read_text())
    recipes=build_pool(solver,cap,load_catalog())
    known={}
    for (parent,s,labels),g in recipes.items():
        if not parent and len(set(labels))==len(labels):
            known[sum(1<<(k-1) for k in labels)]=(s,g)
    del recipes
    known.update(compositions(cap,15,230,4,24,60000))
    pool_n=[(m,m.bit_length(),m.bit_count(),s) for m,(s,g) in known.items()]
    stats=Counter();seen=set()
    for n in range(39,cap+1):
        if n%4==1:continue
        full=(1<<n)-1;total=n*(n+1)*(n+2)//3
        groups=defaultdict(list)
        for m,k,sz,s in pool_n:
            if k<=n:groups[sz,s].append(m)
        for prefix in data['prefixes']:
            r=prefix['n']
            if r not in (8,20,34) or r>=n:continue
            P=prepare(prefix['tiles'])
            for s in range(16,isqrt(total-256)+1,2):
                ds=ranges(P,s,n)
                if any(l>h for l,h in ds):continue
                supported=0
                for lo,hi in ds:supported|=((1<<(hi-lo+1))-1)<<(lo-1)
                forced=full^supported
                for anchors in anchor_pairs(groups,n-r,total-s*s):
                    stats['area_candidates']+=1
                    used=anchors[0] if len(anchors)==1 else anchors[0]|anchors[1]
                    if used&forced!=forced:continue
                    missing=full^used
                    key=(r,s,missing)
                    if key in seen:continue
                    seen.add(key)
                    labels=[k for k in range(1,n+1) if missing&(1<<(k-1))]
                    if not interval_match(ds,n,labels):continue
                    stats['interval_matches']+=1
                    if stats['model_count']>=max_models:continue
                    stats['model_count']+=1
                    st,w=check_boards([(P,s)],n,ms,labels);stats[st]+=1
                    if w:
                        boards=w+[known[m] for m in anchors]
                        for side,tiles in boards:check_box(side,side,tiles)
                        assert sorted(b[0] for _,g in boards for b in g)==list(range(1,n+1)) and len(boards)>=2
                        print(json.dumps({'n':n,'squares':boards}),flush=True);return
        print(json.dumps({'n':n,'counts':stats.copy()}),flush=True)
    print(json.dumps({'complete':True,'counts':stats}),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('solver')
    p.add_argument('--cap',type=int,default=85);p.add_argument('--milliseconds',type=int,default=750)
    p.add_argument('--max-models',type=int,default=400)
    a=p.parse_args();try_complements(a.solver,a.cap,a.milliseconds,a.max_models,True)
