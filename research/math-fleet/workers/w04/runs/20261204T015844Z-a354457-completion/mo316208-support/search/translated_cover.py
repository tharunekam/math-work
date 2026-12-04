"""Extend an unchanged translated C77 cap by one neutral long bridge and neutral high tiles."""
import argparse
from collections import Counter, defaultdict
from itertools import product
from math import lcm
from pathlib import Path
import json
from three_bridge import frozen_seed, pole_table, PACKET


def cycles(edges):
    succ=dict(edges)
    assert len(succ)==len(edges) and len(set(succ.values()))==len(succ)
    seen=set()
    for start in succ:
        if start in seen:continue
        path=set();u=start
        while u in succ and u not in seen:
            path.add(u);seen.add(u);u=succ[u]
        if u in path:return True
    return False


def tiles_by_midpoint(outs,ins):
    """Enumerate each nonempty digon-free subset with zero residue, independently per midpoint."""
    groups=defaultdict(lambda:defaultdict(list))
    for a,b in product(outs,ins):
        if a!=b:groups[a+b][abs(b-a)].append((a,b))
    tiles=[]
    for midpoint,lengths in groups.items():
        scale=lcm(*lengths)
        options=[((None,0),)+tuple((e,scale//(e[1]-e[0])) for e in es) for es in lengths.values()]
        # A denominator that is the only one with its maximal prime-power factor cannot occur.
        # The meet-in-the-middle enumeration is exact without that optimization at these widths.
        mid=len(options)//2
        small=defaultdict(list)
        for picked in product(*options[:mid]):
            small[sum(w for _,w in picked)].append(tuple(e for e,_ in picked if e is not None))
        for picked in product(*options[mid:]):
            cost=sum(w for _,w in picked)
            for left in small.get(-cost,[]):
                tile=left+tuple(e for e,_ in picked if e is not None)
                if tile:tiles.append(tile)
    return tiles


def solve_shift(s, forced, max_nodes):
    seed,_=frozen_seed();C=77+s
    def shift(v):return v+s if v>=0 else v
    base=[(shift(a),shift(b)) for a,b in seed['edges']];assert not pole_table(base)
    bulk=[(C+8*j-a,C+8*j-b) for j in range(100) for a,b in PACKET]
    roof=C+5
    fixed=bulk+base
    outs=sorted(set(range(roof+1))-{a for a,b in fixed});ins=sorted(set(range(roof+1))-{b for a,b in fixed})
    assert len(outs)==5+s and len(ins)==4+s
    index={p:i for i,p in enumerate([(a,0) for a in outs]+[(b,1) for b in ins])}
    def mask(edges):
        z=0
        for a,b in edges:
            if a>=0:z|=1<<index[a,0]
            if b>=0:z|=1<<index[b,1]
        return z
    allmask=(1<<len(index))-1
    raw=tiles_by_midpoint(outs,ins)
    tiles=[]
    for tile in raw:
        if not cycles(fixed+list(tile)):tiles.append((mask(tile),tile))
    by_slot=[[] for p in index]
    for tid,(covered,tile) in enumerate(tiles):
        z=covered
        while z:
            bit=z&-z;by_slot[bit.bit_length()-1].append(tid);z-=bit
    slot=list(index);stats=Counter();candidate=[];eligible=[]
    for u in outs:
        for k in range(1,roof//3+1):
            e=((u,-2*k),(u+3*k,u+k),(u-3*k,u-k))
            if u+3*k not in outs or u-3*k not in outs or u+k not in ins or u-k not in ins:continue
            if -2*k in {b for a,b in base} or cycles(fixed+list(e)):continue
            assert not pole_table(e);eligible.append((u,k,e))
    if forced:eligible=[x for x in eligible if x[:2]==forced]
    for u,k,triple in eligible:
        stats['triple_cases']+=1; selected=[];path_fixed=fixed+list(triple)
        if candidate:break
        memo=set()
        def search(free,source,sink):
            stats['nodes']+=1
            if max_nodes and stats['nodes']>max_nodes:raise TimeoutError('node cap reached')
            if not free:
                if source is not None and sink is not None and source!=sink:
                    complete=base+list(triple)+[e for tid in selected for e in tiles[tid][1]]
                    if not cycles(bulk+complete):
                        assert not pole_table(complete)
                        candidate.append({'C':C,'source':source,'sink':sink,'edges':complete,'u':u,'k':k,'shift':s});return True
                return False
            bitset=free;best=None;options=[];bestcount=10**9
            while bitset:
                bit=bitset&-bitset;bitset-=bit;idx=bit.bit_length()-1;v,d=slot[idx]
                fits=[tid for tid in by_slot[idx] if tiles[tid][0]&free==tiles[tid][0]]
                dummy=(source is None and v!=sink) if d else (sink is None and v!=source)
                degree=len(fits)+int(dummy)
                if degree==0:return False
                if degree<bestcount:bestcount=degree;best=(bit,v,d,dummy);options=fits
            bit,v,d,dummy=best
            for tid in options:
                selected.append(tid)
                if search(free^tiles[tid][0],source,sink):return True
                selected.pop()
            if dummy:
                return search(free^bit,v if d else source,sink if d else v)
            return False
        if search(allmask^mask(triple),None,None):break
    return {'shift':s,'C':C,'forced_center_and_k':forced,'free_out':outs,'free_in':ins,'initial_neutral_tiles':len(raw),'acyclic_tiles':len(tiles),'compatible_triples_after_filter':len(eligible),'stats':dict(stats),'candidates':candidate}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--shift',type=int,required=True,choices=[8,16,24]);p.add_argument('--fixed',nargs=2,type=int);p.add_argument('--max-nodes',type=int,default=0);p.add_argument('--output',required=True,type=Path);args=p.parse_args()
    r=solve_shift(args.shift,tuple(args.fixed) if args.fixed else None,args.max_nodes);args.output.write_text(json.dumps(r,indent=2)+'\n');print({k:v for k,v in r.items() if k not in ['free_in','free_out','candidates']},'cap_count',len(r['candidates']))
if __name__=='__main__':main()
