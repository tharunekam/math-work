"""Independent exact two-edge replay, using a meet-in-the-middle join."""

import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import lcm

from reciprocal_obstruction import source_data


def half(rows, cols, exclude, scale):
    table = [(0, 0, ())]
    for a in rows:
        previous = table
        table = list(previous)
        for i,b in enumerate(cols):
            if a == b or (a,b) in exclude:
                continue
            bit, weight = 1 << i, scale//(b-a)
            table.extend((m | bit, t+weight, h+((a,b),))
                         for m,t,h in previous if not m & bit)
    return table


def run():
    frozen, free_out, free_in = source_data()
    scale = lcm(*range(1,83))
    totals = Counter()
    rare = []
    for old in combinations(frozen,2):
        totals['scope'] += 1
        outs = sorted(free_out+[a for a,b in old if a>=0])
        ins = sorted(free_in+[b for a,b in old if b>=0])
        target = sum(scale//(b-a) for a,b in old if min(a,b)>=0)
        mid = len(outs)//2
        left = half(outs[:mid],ins,old,scale)
        right = half(outs[mid:],ins,old,scale)
        left_masks = Counter(m for m,_,_ in left)
        right_masks = Counter(m for m,_,_ in right)
        totals['matchings'] += sum(x*y for m,x in left_masks.items()
                                   for n,y in right_masks.items() if not m & n)
        right_weights = defaultdict(list)
        for m,t,h in right:
            right_weights[t].append((m,h))
        for m,t,h in left:
            for n,g in right_weights.get(target-t,()):
                if m & n:
                    continue
                totals['moment0'] += 1
                hh = h+g
                delta = [(a,b,1) for a,b in hh] + [(a,b,-1) for a,b in old if min(a,b)>=0]
                if sum(Q(s*(a+b),4*(b-a)) for a,b,s in delta) != -1:
                    continue
                totals['moment01'] += 1
                # n^-3 = sum(dHH p^2/(2d) + 2dHH d) + 2*(-4+source-sink).
                needed = 4 - sum(s*(Q((a+b)**2,16*(b-a)) + (b-a)) for a,b,s in delta)
                unused_in = sorted(set(ins)-{b for a,b in hh})
                unused_out = sorted(set(outs)-{a for a,b in hh})
                eligible = {0} | {s-t for s in unused_in for t in unused_out if s != t}
                rare.append({'releases':old,'high_arcs':hh,'required_source_minus_sink':str(needed),
                             'possible_source_minus_sink':sorted(eligible)})
                if needed in eligible:
                    totals['moment012'] += 1
    assert totals['moment012'] == 0
    print(json.dumps({'counts':dict(totals),'all_three_moments':0,'rare':rare}, indent=2))


if __name__ == '__main__':
    run()
