"""Sufficient first-departure contradictions uniformly over the low binary scale."""
from functools import cache
from itertools import combinations
import json
from pathlib import Path


def masks(powers, slots):
    return {sum(bits) for i in range(slots + 1) for bits in combinations(powers, i)}


def analysis(s):
    base = 1 << s
    powers = [1 << i for i in range(s)]
    positive = masks(powers, 2)
    shifted_positive = {base} | {base+p for p in powers if 4*p <= base}
    forbidden = []
    for micro in range(3):
        negative = masks(powers, 2-micro)
        forbidden.append({a-b for a in positive | shifted_positive for b in negative})
    def excludes(normal_gap, micro):
        return normal_gap in forbidden[micro] and (normal_gap != base or micro > 0)

    # Every tested total is A+tQ, with tQ<B<=A, so there is at most one
    # high coin in an optimum, and the residual digits are binary.
    tests = sorted((t for t in range(1,base) if t.bit_count()<=3),
                   key=lambda t:(t.bit_count(),t))
    @cache
    def residuals(t):
        j=t.bit_count()
        return [(e,bits) for e in range(t) if e.bit_count()<j
                for bits in range(j-e.bit_count())]
    survivors=[];counts={}; examples={}
    for u in range(1,base,2):
        def finish(reason):
            counts[reason]=counts.get(reason,0)+1
        if excludes(u,0):
            finish('direct_mask');continue
        complement=(1<<u.bit_length())-u
        if min(u.bit_count(),complement.bit_count())<=2:
            finish('rank_two_grid');continue
        for t in tests:
            if (u+t).bit_count()!=t.bit_count():
                continue
            if all(excludes(t-e,micro) or excludes(u+t-e,micro)
                   for e,micro in residuals(t)):
                finish('uniform_repair_contradiction')
                examples.setdefault(str(u),t)
                break
        else:
            survivors.append(u)
    return {'s':s,'B_over_Q':base,'eliminated':counts,
            'survivors':survivors,'repair_witnesses':examples}


if __name__=='__main__':
    rows=[analysis(s) for s in range(1,12)]
    Path(__file__).with_suffix('.json').write_text(json.dumps(rows,indent=2)+'\n')
    for row in rows:
        print(row['s'],row['eliminated'],len(row['survivors']),row['survivors'][:12])
