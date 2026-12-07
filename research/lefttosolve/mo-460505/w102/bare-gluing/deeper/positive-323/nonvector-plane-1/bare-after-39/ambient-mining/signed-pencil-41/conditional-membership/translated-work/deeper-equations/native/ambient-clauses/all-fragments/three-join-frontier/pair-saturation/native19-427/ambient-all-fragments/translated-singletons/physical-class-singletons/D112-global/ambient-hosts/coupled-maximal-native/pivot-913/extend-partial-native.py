"""Extend an exact native selection, checking all selected axes directly in F3^7."""
import argparse
import csv
import hashlib
import importlib.util
import itertools
import json
import random
from pathlib import Path

def module():
    loc=Path(__file__).with_name("solve-native-selected.py")
    spec=importlib.util.spec_from_file_location("native",loc)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod

def bits(items):
    return sum(1<<v for v in set(items))

def entries(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask^=bit

def main():
    ap=argparse.ArgumentParser()
    for n in ["domain","signed","forced","marks","initial","out"]: ap.add_argument("--"+n,required=True)
    ap.add_argument("--pivot",type=int,required=True);ap.add_argument("--nodes",type=int,default=10000)
    args=ap.parse_args(); mod=module(); geom,groups,anchor=mod.load_inputs(args)
    from functools import lru_cache
    @lru_cache(maxsize=100000)
    def secant(a,b):
        return bits(mod.other_points(a,b))
    def other(a,b):
        return secant(a,b) if a<b else secant(b,a)
    lookup={}
    orbit={p:set() for p in set.union(*groups.values())}
    for g,opts in groups.items():
        for pair in opts:orbit[pair].add(g)
    for (h,q) in orbit:
        p=tuple(a for k,a in enumerate(geom[h]) if q>>k&1)
        outside=tuple(a for k,a in enumerate(geom[h]) if not(q>>k&1))
        blocked=0
        for a,b in itertools.combinations(p,2): blocked|=other(a,b)
        lookup[h,q]=bits(p),bits(outside),blocked
    def add(state, pair):
        positive,ordinary,forbidden,picks=state
        p,l,extra=lookup[pair]
        assert not (p & (ordinary|forbidden) or l & (ordinary|positive) or extra&positive)
        together=forbidden|extra
        for a in entries(positive):
            for b in entries(p&~positive):
                together |= other(a,b)
        return positive|p,ordinary|l,together,picks+(pair,)
    def available(state, pending):
        positive,ordinary,forbidden,picks=state
        top,used=ordinary|forbidden,ordinary|positive
        opts={}
        for g in pending:
            valid=[]
            for p in groups[g]:
                x,y,z=lookup[p]
                if not(x&top or y&used or z&positive): valid.append(p)
            if valid:opts[g]=sorted(valid)
        return opts
    forbidden=0
    for a,b in itertools.combinations(sorted(anchor),2):forbidden|=other(a,b)
    init=bits(anchor),0,forbidden,()
    original=json.loads(Path(args.initial).read_text())
    for p in sorted({tuple(v) for v in original["chosen_by_group"].values()}):init=add(init,p)
    base=set(groups)-set.union(*(orbit[p] for p in init[3]))
    rng=random.Random(913)
    best=0;nodes=0;seen=set();root_options=available(init,base)
    def visit(state,pending):
        nonlocal best,nodes
        if nodes>=args.nodes:return
        nodes+=1
        key=frozenset(state[3])
        signature=(key,frozenset(pending))
        if signature in seen:return
        seen.add(signature)
        cover=set.union(*(orbit[p] for p in key))
        if len(cover)>best:
            best=len(cover)
            z={"pivot":args.pivot,"input_sha256":hashlib.sha256(Path(args.initial).read_bytes()).hexdigest(),
               "native_groups_covered":best,"distinct_hosts":len(key),"distinct_ordinary_axes":state[1].bit_count(),
               "marked_short_axes":sorted(mod.roots[i] for i in entries(state[0])),
               "chosen_by_group":{g:list(next(p for p in key if g in orbit[p])) for g in sorted(cover)},
               "signed_root_geometry_only":True,"search_nodes_to_witness":nodes,
               "root_additional_group_choice_counts":{str(g):len(v) for g,v in sorted(root_options.items())}}
            Path(args.out).write_text(json.dumps(z,indent=2)+"\n")
            print("covered",best,"distinct hosts",len(key),"short axes",state[0].bit_count(),flush=True)
        opts=available(state,pending)
        if len(cover)+len(opts)<=best:return
        # Add a constrained group first; ignoring the group is also an explicit branch.
        g=min(opts,key=lambda x:(len(opts[x]),x)); decisions=opts[g];rng.shuffle(decisions)
        ranked=[]
        for p in decisions:
            child=add(state,p);next_groups=set(opts)-orbit[p]
            upper=len(cover|orbit[p])+len(available(child,next_groups))
            ranked.append((-upper,child[0].bit_count(),p,child,next_groups))
        for _,_,p,child,next_groups in sorted(ranked,key=lambda r:r[:3]):
            visit(child,next_groups)
        visit(state,set(opts)-{g})
    visit(init,base)
    print(json.dumps({"starting_groups":37-len(base),"individual_additional_groups":len(root_options),"best":best,"searched_nodes":nodes}))
if __name__=="__main__":main()
