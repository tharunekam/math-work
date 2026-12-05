"""Repack complete cyclic orbits and then individual residual six-blocks."""
from itertools import combinations
from pathlib import Path
from random import Random
import sys

from build import read_blocks, develop, write_rows


def orbit(p,t):
    return 66 if p == 66 else 1 + 13*((p-1)//13) + (p-1+t)%13

classes = {}
for e in combinations(range(1,67),2):
    if e not in classes:
        number = max(classes.values(), default=-1) + 1
        for t in range(13):
            classes[tuple(sorted(orbit(p,t) for p in e))] = number
assert max(classes.values()) == 164


def requirements(row):
    return sum(1<<c for c in {classes[e] for e in combinations(sorted(row),2)})


def residual(packing):
    adjacency = [0]+[((1<<66)-1) ^ (1<<(p-1)) for p in range(1,67)]
    for row in packing:
        mask = sum(1<<(p-1) for p in row)
        for p in row:
            adjacency[p] &= ~mask
    def cliques(rem, chosen=()):
        if len(chosen)==6:
            yield chosen
        else:
            while rem.bit_count() >= 6-len(chosen):
                p = (rem & -rem).bit_length()
                rem &= rem-1
                yield from cliques(rem & adjacency[p], chosen+(p,))
    return cliques((1<<66)-1)


def pack(rows, size, budget, rng):
    rng.shuffle(rows)
    masks = [requirements(row) for row in rows]
    incidences = [0]*165
    for i, mask in enumerate(masks):
        while mask:
            x = (mask & -mask).bit_length()-1
            mask &= mask-1
            incidences[x] |= 1<<i
    conflicts = []
    for mask in masks:
        neighbors = 0
        while mask:
            x = (mask & -mask).bit_length()-1
            mask &= mask-1
            neighbors |= incidences[x]
        conflicts.append(neighbors)
    nodes = 0
    def choose(available, required):
        nonlocal nodes
        if not required: return []
        nodes += 1
        if nodes >= budget: return None
        while available.bit_count() >= required:
            i = (available & -available).bit_length()-1
            available &= available-1
            tail = choose(available & ~conflicts[i],required-1)
            if tail is not None: return [rows[i],*tail]
            if nodes>=budget:break
        return None
    return choose((1<<len(rows))-1,size)


def main():
    source, out, seed, trials = sys.argv[1:5]
    rng=Random(int(seed))
    original=read_blocks(Path(source))
    current=original[:]
    best=len(current)*13
    for t in range(int(trials)):
        # Preserve the four secant orbits on the two disjoint projection sets.
        remove=set(rng.sample(range(4,len(current)),rng.choice([2,2,3,3,4])))
        core=[b for i,b in enumerate(current) if i not in remove]
        unique={}
        for row in residual(develop(core)):
            if (row[0]-1)%13: continue
            mask=requirements(row)
            if mask.bit_count()==15:
                unique[mask]=row
        options=list(unique.values())
        chosen=pack(options,10-len(core),15000,rng)
        if chosen is not None:
            write_rows(Path(out+'-10.txt'),core+chosen)
            print('ten orbits',t,len(options),flush=True)
            return
        alternative=pack(options,9-len(core),7000,rng)
        if alternative is not None:current=core+alternative
        developed=develop(current)
        extra=list(residual(developed)); all_extra=len(extra)
        while extra:
            rng.shuffle(extra)
            # Among a small random sample take the least constrained six-block.
            row=min(extra[:30],key=lambda r:sum(len(set(r)&set(s))>=2 for s in extra))
            developed.append(row)
            extra=[s for s in extra if len(set(row)&set(s))<2]
        if len(developed)>best:
            best=len(developed)
            write_rows(Path(f'{out}-{best}-materialized.txt'),developed)
            print('blocks',t,best,all_extra,flush=True)
        if t%50==0:
            print('trial',t,'core',len(core),'candidates',len(options),'best',best,flush=True)
        if t%17==16:current=original[:]

if __name__=='__main__':main()
