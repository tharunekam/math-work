"""Enumerate extra-to-leaf incidence up to all swaps of binary-tree children.

A row of the mask is an extra point, so it is attached to (some of) the
opposite tree's 16 line leaves. Each extra has up to one neighbor in each
half, as the fixed path between any two distinct leaves in a half has
length at most six. A leaf can accept at most two attachments.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
from pathlib import Path
import json
from excess_partition import rows

def transpose(mask):
    return sum(((mask>>(4*i+j))&1)<<(4*j+i) for i in range(4) for j in range(4))

@lru_cache(None)
def half_subtree(depth, assigned):
    if depth==0:
        return ((assigned,),) if assigned.bit_count()<=2 else ()
    result=set()
    subset=assigned
    while True:
        rest=assigned^subset
        if subset<=rest:
            for a,b in product(half_subtree(depth-1,subset),half_subtree(depth-1,rest)):
                result.add(min(a,b)+max(a,b))
        if not subset:break
        subset=(subset-1)&assigned
    return tuple(sorted(result))

@lru_cache(None)
def patterns(degrees):
    if 0 in degrees:return ()
    both=sum(1<<i for i,d in enumerate(degrees) if d==1)
    once=sum(1<<i for i,d in enumerate(degrees) if d==2)
    result=set()
    subset=once
    while True:
        other=once^subset
        if subset<=other:
            for a,b in product(half_subtree(3,both|subset),half_subtree(3,both|other)):
                result.add(min(a,b)+max(a,b))
        if not subset:break
        subset=(subset-1)&once
    return tuple(sorted(result))

def degree_tuple(m):
    return tuple(r.bit_count() for r in rows(m))

def catalogue(rep):
    rows_out=[]
    for case in rep['representatives']:
        m=case['mask']; u=patterns(degree_tuple(m));v=patterns(degree_tuple(transpose(m)))
        if u and v:
            rows_out.append({'mask':m,'point_extra_patterns':len(u),'line_extra_patterns':len(v),
                             'pairs':len(u)*len(v)})
    return rows_out

if __name__=='__main__':
    out=Path(__file__).resolve().parent
    r=catalogue(json.loads((out/'excess-partition.json').read_text()))
    (out/'leaf-attachment-counts.json').write_text(json.dumps(r,indent=2)+'\n')
    print('surviving excess masks',len(r),'raw rooted pattern pairs',sum(x['pairs'] for x in r))
    print('mask sizes',Counter(x['mask'].bit_count() for x in r))
