"""Independently verify cyclic-block certificates and the oriented first moment."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path


def geometry(n, k):
    triples = list(combinations(range(n), 3))
    index = {t: i for i, t in enumerate(triples)}
    classes = {}
    block_of = {}
    for triple in triples:
        # Find the actual orbit by closure under one rotation, independently of the solver's min-key rule.
        if triple in block_of:
            continue
        orbit = []
        current = triple
        while current not in orbit:
            orbit.append(current)
            current = tuple(sorted((v + 1) % n for v in current))
        block_id=len(classes)
        classes[block_id] = [index[t] for t in orbit]
        for t in orbit:
            block_of[t] = block_id
    subsets = []
    for vertices in combinations(range(n), k):
        subsets.append([(block_of[t], index[t]) for t in combinations(vertices, 3)])
    return triples, classes, subsets


def conditional_mean(conditions, assignments):
    total = Fraction()
    for prescribed in conditions:
        for colour in (0,1):
            if any(bit != (sign ^ colour) for block, sign in prescribed.items()
                   if (bit := assignments.get(block)) is not None):
                continue
            unset=sum(block not in assignments for block in prescribed)
            total += Fraction(1, 1 << unset)
    return total


def inspect(row):
    n,k=row['n'],row['k']
    triples, classes, subsets=geometry(n,k)
    signs=[int(x) for x in row['signs']]
    assert len(signs)==len(triples) and set(signs)<={0,1}
    conditions=[]
    histogram=Counter()
    rainbow=0
    for group in subsets:
        desired=defaultdict(set)
        for block, i in group: desired[block].add(signs[i])
        rainbow += len(desired)==comb(k,3)
        if any(len(bits)>1 for bits in desired.values()):continue
        conditions.append({block:next(iter(bits)) for block,bits in desired.items()})
        histogram[len(desired)]+=1
    initial=conditional_mean(conditions,{})
    assert initial==Fraction(row['minimum_found_units'],row['denominator'])
    assert rainbow==row['rainbow_lower_units'] and len(classes)==row['blocks']
    # Method of conditional expectations: fix each orientation to minimize the exact remaining mean.
    orient={}
    for bid in classes:
        values=[conditional_mean(conditions,orient|{bid:bit}) for bit in (0,1)]
        orient[bid]=int(values[1]<values[0])
    chosen=sum(len({signs[i]^orient[b] for b,i in group})==1 for group in subsets)
    assert conditional_mean(conditions,orient)==chosen and chosen<=initial
    return {'n':n,'k':k,'triple_count':len(triples),'block_sizes':dict(sorted(Counter(map(len,classes.values())).items())),
            'compatible_by_distinct_blocks':dict(sorted(histogram.items())),
            'always_compatible_rainbow_subsets':rainbow,'exact_expected':str(initial),
            'independent_triple_baseline':str(Fraction(comb(n,k),1<<(comb(k,3)-1))),
            'orientation':''.join(str(orient[b]) for b in classes),'monochromatic_sets_in_orientation':chosen}


def small_oracle(row):
    n,k=row['n'],row['k']
    triples,classes,subsets=geometry(n,k)
    assert len(triples)<=20
    test_masks=[sum(1<<i for _,i in s) for s in subsets]
    masks=[sum(1<<i for i in orbit) for orbit in classes.values()]
    shifts=[0]
    for b in masks:shifts += [s^b for s in shifts]
    free_indices=sorted(set(range(len(triples)))-{min(ids) for ids in classes.values()})
    best=None;count=0
    for free in range(1<<len(free_indices)):
        signs=sum(1<<i for j,i in enumerate(free_indices) if free>>j & 1)
        mono=0
        for flip in shifts:
            colouring=signs^flip
            mono+=sum(colouring&s in (0,s) for s in test_masks)
        if best is None or mono<best: best,count=mono,1
        elif mono==best:count+=1
    value=Fraction(best,len(shifts))
    assert value==Fraction(row['minimum_found_units'],row['denominator'])
    return {'full_colourings_tested':1<<len(triples),'gauge_orbits_tested':1<<len(free_indices),
            'orientations_per_gauge':len(shifts),'optimal_sign_gauges':count,'global_minimum_expected':str(value)}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('certificate',type=Path);p.add_argument('--small-exhaustive',action='store_true')
    args=p.parse_args();rows=json.loads(args.certificate.read_text())
    answer=[inspect(row) for row in rows]
    if args.small_exhaustive:
        for row,r in zip(rows,answer):
            if row['globally_exhaustive']:r['independent_full_colour_oracle']=small_oracle(row)
    print(json.dumps(answer,indent=2))
