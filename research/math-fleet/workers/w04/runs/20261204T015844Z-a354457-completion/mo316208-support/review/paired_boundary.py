"""Close asymmetric C181 degree slots using up to four exact forward/reverse pairs."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random
import time

from paired_audit import acyclic,context,eligible,group
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues,verified_cap


def search(ctx,candidates,hh,center,budget):
    base=ctx[0]+group(center,1,True)+hh;usedO={a for a,b in base};usedI={b for a,b in base}
    if len(usedO)!=len(base) or len(usedI)!=len(base):return None,0
    L=sum(1<<a for a in ctx[2]-usedO-{131});R=sum(1<<b for b in ctx[3]-usedI-{143});full=[];by={}
    for key,es in candidates.items():
        u,k,f=key
        if (k,f)==(1,True) or any(a in usedO or b in usedI for a,b in es):continue
        A=sum(1<<a for a,b in es if a>=0);B=sum(1<<b for a,b in es if b>=0)
        if A&L!=A or B&R!=B:continue
        j=len(full);full.append((key,A,B,1<<k))
        for a,b in es:
            if a>=0:by.setdefault((0,a),[]).append(j)
            if b>=0:by.setdefault((1,b),[]).append(j)
    chosen=[];seen=set();nodes=0
    def go(o,i,fl,rl):
        nonlocal nodes
        nodes+=1
        if nodes>budget:raise TimeoutError
        if (o,i,fl,rl) in seen:return None
        a=o^i
        if a and a.bit_count()>5*(8-fl.bit_count()-rl.bit_count()):return None
        if not a and not o.bit_count()%2 and fl.bit_count()==rl.bit_count():return chosen[:],o
        if len(chosen)==8:return None
        def valid(j):
            (u,k,f),A,B,b=full[j];low=fl if f else rl
            return low.bit_count()<4 and not low&b and A&o==A and B&i==B
        opts=None
        if not a:opts=[j for j in range(len(full)) if valid(j)]
        while a:
            bit=a&-a;a^=bit;u=bit.bit_length()-1
            choices=[j for j in by.get((int(not o&bit),u),[]) if valid(j)]
            if not choices:return None
            if opts is None or len(choices)<len(opts):opts=choices
        opts.sort(key=lambda j:(o^i^full[j][1]^full[j][2]).bit_count())
        for j in opts:
            key,A,B,b=full[j];chosen.append(key);z=go(o^A,i^B,fl|(b if key[2] else 0),rl|(0 if key[2] else b));chosen.pop()
            if z is not None:return z
        seen.add((o,i,fl,rl));return None
    try:return go(L,R,0,0),nodes
    except TimeoutError:return None,nodes


def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=180);p.add_argument('--seed',type=int,default=196);p.add_argument('--all-centers',action='store_true');args=p.parse_args()
    folder=Path(__file__).parent;ctx=context();rows=eligible(ctx);tiles=json.loads((folder/'F9-rows.json').read_text());ids=json.loads((folder/'F9-frontier.json').read_text())['row_ids'];rng=random.Random(args.seed)
    centers=[k[0] for k in rows if k[1:]==(1,True)] if args.all_centers else [9]
    masks=[()];stats=Counter();start=time.monotonic()
    for k in (1,2,3,4,5,6):
        groups=list(combinations(ids,k));rng.shuffle(groups);masks+=groups
    for drop in masks:
        if time.monotonic()-start>=args.seconds:break
        hh=[tuple(e) for j in ids if j not in drop for e in tiles[j]];assert not residues(hh)
        for c in centers:
            sol,nodes=search(ctx,rows,hh,c,10000);stats['scopes']+=1;stats['nodes']+=nodes
            if nodes>10000:stats['bounded']+=1
            if sol is None:continue
            selected,poolmask=sol;pool=sorted(j for j in range(187) if poolmask>>j&1)
            cap=ctx[0]+group(c,1,True)+hh+[e for k in selected for e in rows[k]]
            for a,b in zip(pool[::2],pool[1::2]):cap.extend([(a,b),(b,a)])
            assert is_zero_function(cap) and not residues(cap)
            all_edges=ctx[1]+cap;assert len({a for a,b in all_edges})==len(all_edges)==len({b for a,b in all_edges})
            omittedO=set(range(187))-{a for a,b in all_edges};omittedI=set(range(187))-{b for a,b in all_edges};assert omittedO=={131} and omittedI=={143}
            witness={'C':181,'source':143,'sink':131,'center':c,'optional_rows':selected,'high_edges_without_digons':hh,'digon_vertices':pool,'edges':cap,'acyclic':verified_cap(181,cap,143,131),'stats':dict(stats)}
            (folder/'paired-integral-degree-cover.json').write_text(json.dumps(witness)+'\n');print('FOUND',c,len(selected)//2,'pairs',len(pool)//2,'digons','acyclic',witness['acyclic'],flush=True);return
    print(dict(stats),flush=True)


if __name__=='__main__':main()
