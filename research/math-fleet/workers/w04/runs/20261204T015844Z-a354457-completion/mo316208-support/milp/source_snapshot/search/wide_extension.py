"""Necessary isolated-port audit and small neutral-tile library for translated C77."""
from collections import defaultdict
from itertools import combinations, product
from math import gcd,lcm
from pathlib import Path
import argparse,json
from three_bridge import PACKET, frozen_seed, pole_table


def input_data(s):
    seed,_=frozen_seed();C=77+s;roof=C+5
    base=[tuple(x+s if x>=0 else x for x in e) for e in seed['edges']]
    bulk=[(C+8*j-a,C+8*j-b) for j in range(100) for a,b in PACKET]
    occupied=bulk+base
    outs=sorted(set(range(roof+1))-{a for a,b in occupied});ins=sorted(set(range(roof+1))-{b for a,b in occupied})
    assert not pole_table(base)
    return C,base,bulk,outs,ins


def midpoint_candidates(outs,ins):
    groups=defaultdict(list)
    for a,b in product(outs,ins):
        if a!=b:groups[a+b].append((a,b))
    surviving={}; dropped=0
    for p, arcs in groups.items():
        scale=lcm(*(abs(b-a) for a,b in arcs));ws={e:scale//(e[1]-e[0]) for e in arcs}
        # A nonzero residue must be cancelled by some combination of the surviving other arcs.
        # The reversed edge would close a directed digon and is excluded from that combination.
        while True:
            bad=set()
            for e,c in ws.items():
                modulus=gcd(*(abs(w) for f,w in ws.items() if f!=e and f!=e[::-1]))
                if modulus==0 or c%modulus:bad.add(e)
            if not bad:break
            for e in bad:del ws[e]
            dropped+=len(bad)
        if ws:surviving[p]=ws
    return surviving,dropped


def small_tiles(groups,arity):
    triples=set();quads=set();quints=set()
    for p,ws in groups.items():
        arcs=list(ws);pairs=defaultdict(list);single={w:e for e,w in ws.items()}
        for left,right in combinations(arcs,2):
            if left==right[::-1]:continue
            a=ws[left]+ws[right];other=single.get(-a)
            if other and other not in (left,right) and other[::-1] not in (left,right):
                triples.add(tuple(sorted([left,right,other])))
            pairs[a].append((left,right))
        if arity>=4:
            for val,lst in pairs.items():
                if val<=0 or -val not in pairs:continue
                for first in lst:
                    for second in pairs[-val]:
                        edges=first+second
                        if len({abs(a-b)for a,b in edges})==4:quads.add(tuple(sorted(edges)))
        if arity>=5:
            for first in combinations(arcs,3):
                lens={abs(a-b) for a,b in first}
                if len(lens)!=3:continue
                for pair in pairs.get(-sum(ws[e] for e in first),[]):
                    if all(abs(a-b)not in lens for a,b in pair):quints.add(tuple(sorted(first+pair)))
    return triples,quads,quints


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--shift',required=True,type=int);p.add_argument('--arity',default=0,type=int,choices=[0,3,4,5]);p.add_argument('--output',required=True,type=Path);args=p.parse_args()
    C,base,bulk,O,I=input_data(args.shift);groups,dropped=midpoint_candidates(O,I);arcs={e for vals in groups.values() for e in vals};tiles=small_tiles(groups,args.arity) if args.arity else (set(),set(),set());
    union=set().union(*tiles);covered={e for tile in union for e in tile}
    report={'shift':args.shift,'C':C,'arity':args.arity,'free_out':O,'free_in':I,'modular_prune_dropped':dropped,'arcs_surviving_necessary_test':len(arcs),'impossible_hh_out':sorted(set(O)-{a for a,b in arcs}),'impossible_hh_in':sorted(set(I)-{b for a,b in arcs}),'n3':len(tiles[0]),'n4':len(tiles[1]),'n5':len(tiles[2]),'uncovered_by_small_tiles_out':sorted(set(O)-{a for a,b in covered}),'uncovered_by_small_tiles_in':sorted(set(I)-{b for a,b in covered})}
    if args.arity:report['tiles_file']=args.output.with_suffix('.tiles.json').name;args.output.with_suffix('.tiles.json').write_text(json.dumps(sorted(union),separators=(',',':'))+'\n')
    args.output.write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ['free_out','free_in','uncovered_by_small_tiles_out','uncovered_by_small_tiles_in']});print('uncovered small:',report['uncovered_by_small_tiles_out'],report['uncovered_by_small_tiles_in']) if args.arity else None

if __name__=='__main__':main()
