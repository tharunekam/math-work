"""Exact direction and covering audit for the 29 separated-slope templates."""
from fractions import Fraction
from functools import reduce
from itertools import combinations
import json
from operator import or_
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
audit = run_path(str(here/'convex-check.py'))
ids = [(k,d) for k in range(1,4) for d in range(16)]
full = (1 << len(ids)) - 1
special = [(3,15),(3,10),(3,7),(3,1),(2,15),(2,10),(1,7)]

def mask_for_word(word):
    mask = 0
    for bit,(k,d) in enumerate(ids):
        required = audit['TURNS'][k]
        for start,sign in required.items():
            if d not in range(start,start+3):
                j = start - (d < start)
                if bool(word & (1<<j)) != (sign > 0):
                    break
        else:
            mask |= 1<<bit
    return mask

def longest(triples):
    up = [[2]*15 for _ in range(15)]
    down = [[2]*15 for _ in range(15)]
    for (a,b,c),pos in triples.items():
        target = up if pos else down
        target[b][c] = max(target[b][c],target[a][b]+1)
    return max(map(max,up)),max(map(max,down))

def projections(y, masks):
    ties = sorted({Fraction(y[i]-y[j],j-i) for i,j in combinations(range(15),2)})
    intervals = [ties[0]-1,ties[-1]+1]
    intervals += [Fraction(l.numerator+r.numerator,l.denominator+r.denominator)
                  for l,r in zip(ties,ties[1:])]
    # The previous end index must precede the new end index for the chain recurrence.
    triples = sorted(combinations(range(15),3),key=lambda t:t[::-1])
    pts=list(enumerate(y))
    for f in intervals:
        a,b = f.numerator,f.denominator
        sorted_points = sorted((a*x+b*v,-x) for x,v in pts)
        assert all(l[0]<r[0] for l,r in zip(sorted_points,sorted_points[1:]))
        for h in (1,-1):
            ordered = sorted_points if h==1 else [(-x,y) for x,y in reversed(sorted_points)]
            turns = {s:audit['area'](*(ordered[i] for i in s))>0 for s in triples}
            word = sum(1<<i for i in range(13) if turns[i,i+1,i+2])
            for v,w in [(1,word),(-1,8191^word)]:
                mask = masks[w]
                if not mask:
                    continue
                cup,cap = longest(turns)
                if v==-1:
                    cup,cap = cap,cup
                if cup<=4 and cap==5:
                    yield mask,(w,a,b,h,v)

def union(masks):
    return reduce(or_,masks,0)

def main():
    gen = run_path(str(here/'construction'/'planar.py'))
    seeds = list(gen['enumerate_sets']().values())
    assert len(seeds)==29
    masks = [mask_for_word(w) for w in range(8192)]
    witnesses = []
    adm_words = set()
    for y in seeds:
        assert audit['check_geometry'](list(enumerate(y)))['hull_size_for_six']['6']==0
        choices = {}
        for mask,witness in projections(y,masks):
            choices.setdefault(mask,witness)
            adm_words.add(witness[0])
        witnesses.append(choices)
    all_masks = set.union(*(set(rows) for rows in witnesses))
    blocker = sum(1<<ids.index(k) for k in special)
    assert all((m & blocker).bit_count()<=1 for m in all_masks)
    candidates = [i for i,rows in enumerate(witnesses) if union(rows)==full]
    for seed_id in candidates:
        rows = witnesses[seed_id]
        maximal = [m for m in rows if not any((m|n)==n and m!=n for n in rows)]
        cover = next((option for option in combinations(maximal,len(special)) if union(option)==full),None)
        if cover is not None:
            break
    assert cover is not None
    y = seeds[seed_id]
    projections_out = []
    for mask in cover:
        w,a,b,h,v = witnesses[seed_id][mask]
        points = sorted((h*(a*x+b*z),-v*x) for x,z in enumerate(y))
        assert audit['check_geometry'](points)['hull_size_for_six']['6']==0
        projections_out.append(dict(A=a,B=b,h=h,v=v,word=w,cases=[ids[i] for i in range(48) if mask&(1<<i)]))
    summary = dict(templates=len(seeds),admissible_words_with_nonempty_coverage=len(adm_words),
                   distinct_nonempty_masks=len(all_masks),templates_covering_all_cases=len(candidates),
                   minimum_templates=1,minimum_projected_lists=len(cover))
    out = dict(summary=summary,single_seed_index=seed_id,single_seed_y=y,seed_x=list(range(15)),
               coordinate_rule='X=h*(A*x+B*y), Y=-v*x, sort by increasing X.',
               projections=projections_out,seven_pairwise_incompatible_cases=special,
               catalog_masks=[hex(m) for m in sorted(all_masks)])
    (here/'catalog-cover.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(summary))
if __name__=='__main__':
    main()
