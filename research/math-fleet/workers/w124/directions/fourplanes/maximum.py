"""Maximum pair-compatible residual six-block set. The search's bound is a proper coloring."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
from build import read_blocks, write_rows
from neighborhood import residual


def maximum(rows):
    pairsets=[frozenset(combinations(sorted(r),2)) for r in rows]
    neighbors=[0]*len(rows)
    for i in range(len(rows)):
        for j in range(i):
            if pairsets[i].isdisjoint(pairsets[j]):
                neighbors[i]|=1<<j
                neighbors[j]|=1<<i
    best=[]
    nodes=0
    def color(candidates):
        order=[]; bounds=[]; k=0
        while candidates:
            available=candidates
            k+=1
            while available:
                bit=available&-available
                i=bit.bit_length()-1
                order.append(i);bounds.append(k)
                candidates &= ~bit
                available &= ~bit & ~neighbors[i]
        return order,bounds
    def branch(candidates,chosen):
        nonlocal best,nodes
        nodes += 1
        order,bounds=color(candidates)
        for i,k in zip(reversed(order),reversed(bounds)):
            if len(chosen)+k<=len(best):return
            rest=candidates & neighbors[i]
            if rest:branch(rest,[*chosen,i])
            elif len(chosen)+1>len(best):best=[*chosen,i]
            candidates &= ~(1<<i)
    branch((1<<len(rows))-1,[])
    return [rows[i] for i in best],nodes


if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('input',type=Path);args.add_argument('output',type=Path)
    args.add_argument('--first',type=int,default=117)
    a=args.parse_args()
    core=read_blocks(a.input)[:a.first]
    candidates=sorted(residual(core))
    selected,nodes=maximum(candidates)
    write_rows(a.output,core+selected)
    print('core',len(core),'candidates',len(candidates),'maximum',len(selected),'search nodes',nodes,'total',len(core+selected))
