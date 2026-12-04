"""Exact unsigned-port DFS with all neutral groups on restricted F9 neighborhoods."""
import argparse
from collections import defaultdict
from itertools import combinations,product
import json
from pathlib import Path
import random
import sys
import time

folder=Path(__file__).resolve().parent;sys.path.insert(0,str(folder.parent/'search'))
from direct_cap import midpoint_candidates,restrict_group
from three_gadget import instance
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues


def all_tiles(O,I,limit):
    groups,_=midpoint_candidates(O,I);tiles=[]
    for w in groups.values():
        w,_=restrict_group(w);by_length=defaultdict(list)
        for e,x in w.items():by_length[abs(e[0]-e[1])].append((e,x))
        opts=[[(None,0)]+v for v in by_length.values()];half=len(opts)//2
        if len(opts)>limit:return None
        left=defaultdict(list)
        for p in product(*opts[:half]):left[sum(x for _,x in p)].append(tuple(e for e,_ in p if e))
        for p in product(*opts[half:]):
            r=tuple(e for e,_ in p if e)
            for l in left.get(-sum(x for _,x in p),[]):
                t=l+r
                if t:tiles.append((sum(1<<a for a,b in t),sum(1<<b for a,b in t),t))
                if len(tiles)>100000:return None
    return tiles


def solve(O,I,tiles,budget):
    by=defaultdict(list);calls=0;selection=[];cache=set()
    for j,(x,y,t) in enumerate(tiles):
        for a,b in t:by[0,a].append(j);by[1,b].append(j)
    om=sum(1<<a for a in O);im=sum(1<<b for b in I)
    def go(o,i):
        nonlocal calls
        calls+=1
        if calls>budget:raise TimeoutError
        if (o,i) in cache:return None
        compare=o^i
        if not compare:
            if o.bit_count()%2==0:return list(selection)
            # A nonempty neutral component of odd size could change the parity.
            choices=[j for j,(a,b,t) in enumerate(tiles) if a&o==a and b&i==b]
        else:
            choices=None
            while compare:
                bit=compare&-compare;compare^=bit;v=bit.bit_length()-1
                z=[j for j in by[int(not o&bit),v] if tiles[j][0]&o==tiles[j][0] and tiles[j][1]&i==tiles[j][1]]
                if not z:return None
                if choices is None or len(z)<len(choices):choices=z
            choices.sort(key=lambda j:(o^i^tiles[j][0]^tiles[j][1]).bit_count())
        for j in choices:
            a,b,t=tiles[j];selection.append(t);found=go(o^a,i^b);selection.pop()
            if found is not None:return found
        cache.add((o,i));return None
    try:return go(om,im),calls,'complete'
    except TimeoutError:return None,calls,'budget'


def main():
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=180);p.add_argument('--seed',type=int,default=81);p.add_argument('--start',type=Path,default=folder/'F9-frontier.json');args=p.parse_args()
    meta,fixed,bulk=instance(9);rows=json.loads((folder/'F9-rows.json').read_text());old=json.loads(args.start.read_text());ids=old['row_ids'];O=set(meta['free_out'])-{131};I=set(meta['free_in'])-{143};rng=random.Random(args.seed);masks=[set()]
    for k in (1,2,3,4):
        batches=list(combinations(ids,k));rng.shuffle(batches);masks.extend(map(set,batches))
    count=defaultdict(int);start=time.monotonic()
    for drop in masks:
        if time.monotonic()-start>args.seconds:break
        oldhh=[tuple(e) for j in ids if j not in drop for e in rows[j]];o=O-{a for a,b in oldhh};i=I-{b for a,b in oldhh};tiles=all_tiles(o,i,16)
        if tiles is None:count['group_limit']+=1;continue
        result,n,status=solve(o,i,tiles,30000);count[status]+=1;count['nodes']+=n
        if result is None:continue
        hh=oldhh+[e for t in result for e in t];l=O-{a for a,b in hh};r=I-{b for a,b in hh};assert l==r and len(l)%2==0 and not residues(hh);pool=sorted(l)
        edges=fixed+hh
        for a,b in zip(pool[::2],pool[1::2]):edges.extend([(a,b),(b,a)])
        assert is_zero_function(edges) and len({a for a,b in edges+bulk})==len({b for a,b in edges+bulk})==len(edges+bulk)
        record={'C':181,'source':143,'sink':131,'edges':edges,'nondigon_HH':hh,'digon_vertices':pool,'released':sorted(drop),'stats':dict(count)}
        (folder/'F9-integral-cyclic-degree-cover.json').write_text(json.dumps(record)+'\n');print('FOUND degree cover',len(hh),'nondigon HH',len(pool)//2,'added digons',flush=True);break
    print(dict(count),flush=True)


if __name__=='__main__':main()
