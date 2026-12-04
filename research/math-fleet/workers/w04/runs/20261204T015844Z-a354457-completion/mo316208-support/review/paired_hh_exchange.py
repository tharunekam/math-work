"""Search acyclic improvements with exact higher-arity midpoint groups."""
import argparse
from collections import Counter,defaultdict
from itertools import combinations,product
import json
from math import gcd,lcm
from pathlib import Path
import random
import time

from paired_audit import acyclic,context,eligible,verify
from reconstruct_general import residues


def tiles_for(O,I,prefix,limit):
    pred={b:a for a,b in prefix};component={}
    for t in O|I:
        u=t
        while u in pred:u=pred[u]
        component[t]=u
    raw=defaultdict(dict)
    for a in O:
        for b in I:
            if component[a]!=component[b] and a!=b:raw[a+b][a,b]=b-a
    allrows=[]
    for mids,g in raw.items():
        scale=lcm(*(abs(d) for d in g.values()));w={e:scale//d for e,d in g.items()}
        while w:
            kill=[]
            for e,z in w.items():
                div=gcd(*(abs(y) for f,y in w.items() if f!=e and f!=e[::-1]))
                if not div or z%div:kill.append(e)
            if not kill:break
            for e in kill:del w[e]
        options=defaultdict(list)
        for e,z in w.items():options[abs(e[0]-e[1])].append((e,z))
        options=[[(None,0)]+x for x in options.values()]
        if len(options)>limit:return None
        half=len(options)//2;left=defaultdict(list)
        for c in product(*options[:half]):left[sum(x for _,x in c)].append(tuple(e for e,x in c if e))
        for c in product(*options[half:]):
            right=tuple(e for e,x in c if e)
            for le in left.get(-sum(x for _,x in c),[]):
                row=le+right
                if row and acyclic([(component[a],component[b]) for a,b in row]):
                    allrows.append((sum(1<<a for a,b in row),sum(1<<b for a,b in row),row))
                if len(allrows)>30000:return None
    return allrows


def improve(O,I,prefix,oldcount,tiles,budget):
    by=defaultdict(list)
    for j,(a,b,row) in enumerate(tiles):
        for u,v in row:by[0,u].append(j);by[1,v].append(j)
    nodes=0;chosen=[]
    def go(o,i,k):
        nonlocal nodes
        nodes+=1
        if nodes>budget:raise TimeoutError
        if k>oldcount:
            es=[e for j in chosen for e in tiles[j][2]]
            if acyclic(prefix+es):return es
            return None
        if k+min(o.bit_count(),i.bit_count())<=oldcount:return None
        best=None;pivot=None
        for side,mask in ((0,o),(1,i)):
            while mask:
                bit=mask&-mask;mask^=bit;u=bit.bit_length()-1
                opts=[j for j in by[side,u] if tiles[j][0]&o==tiles[j][0] and tiles[j][1]&i==tiles[j][1]]
                if not opts:
                    if side==0:o^=bit
                    else:i^=bit
                    if k+min(o.bit_count(),i.bit_count())<=oldcount:return None
                elif best is None or len(opts)<len(best):best=opts;pivot=(side,bit)
        if not best:return None
        for j in sorted(best,key=lambda x:-len(tiles[x][2])):
            a,b,row=tiles[j];chosen.append(j);v=go(o^a,i^b,k+len(row));chosen.pop()
            if v is not None:return v
        s,bit=pivot;return go(o^(bit if s==0 else 0),i^(bit if s else 0),k)
    try:return go(sum(1<<v for v in O),sum(1<<v for v in I),0),nodes
    except TimeoutError:return None,nodes


def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=180);p.add_argument('--seed',type=int,default=89);p.add_argument('--input',type=Path);args=p.parse_args();folder=Path(__file__).parent;inputfile=args.input or folder.parent/'search/C181-paired-walk.json';payload=json.loads(inputfile.read_text());ctx=context();rows=eligible(ctx);verify(payload,ctx,rows);old=list(map(tuple,payload['hh_edges']));extra=[(payload['center'],1,True)]+list(map(tuple,payload['optional_rows']))
    base=ctx[0]+[e for key in extra for e in rows[key]];out=(ctx[2]-{131})-{a for a,b in base};inc=(ctx[3]-{143})-{b for a,b in base};start=time.monotonic();rng=random.Random(args.seed);stats=Counter()
    while time.monotonic()-start<args.seconds:
        by=defaultdict(list)
        for a,b in old:by[a+b].append((a,b))
        mids=list(by);cases=[]
        for k in (1,2,3,4,5,6):
            batch=list(combinations(mids,k));rng.shuffle(batch);cases.extend(batch[:2000])
        changed=False
        for drop in cases:
            if time.monotonic()-start>=args.seconds:break
            fixed=[(a,b) for a,b in old if a+b not in drop];prefix=ctx[1]+base+fixed
            O=out-{a for a,b in fixed};I=inc-{b for a,b in fixed};tiles=tiles_for(O,I,prefix,15)
            if tiles is None:stats['tile_limit']+=1;continue
            if not any(len(t)>4 for a,b,t in tiles):stats['small_only']+=1;continue
            es,nodes=improve(O,I,prefix,len(old)-len(fixed),tiles,18000);stats['nodes']+=nodes;stats['cases']+=1
            if es is None:continue
            old=fixed+es;payload['hh_edges']=sorted(old);payload['hh_count']=len(old);payload['score']=len(old)+5*(len(extra)//2);info=verify(payload,ctx,rows);assert not residues(old)
            (folder/'paired-improved.json').write_text(json.dumps(payload)+'\n');print('verified improved',payload['score'],'removed midpoints',drop,flush=True);changed=True;break
        if not changed:break
    print(dict(stats),'best',payload['score'],flush=True)


if __name__=='__main__':main()
