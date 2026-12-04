"""Rank all six-prime starting residue systems on the exact 62-bit even shift set."""

import heapq
import itertools
import json
from pathlib import Path

from first_joint_wheel import terms


def run():
    limit=1<<62
    fib,cats=terms(limit)
    shifts=sorted({f+c for f in fib for c in cats if f+c<=limit-3 and (f+c)%2==0})
    full=(1<<len(shifts))-1
    primes=(3,17,19,29,31,53)
    masks=[]
    for p in primes:
        bits=[0]*p
        for i,z in enumerate(shifts):
            bits[z%p]|=1<<i
        masks.append(bits)
    inner=[(a,b,c,masks[3][a]|masks[4][b]|masks[5][c]) for a,b,c in
           itertools.product(range(29),range(31),range(53))]
    good=[]
    fixed_scores=[]
    seen=0
    for i,j,k in itertools.product(range(3),range(17),range(19)):
        remaining=full&~(masks[0][i]|masks[1][j]|masks[2][k])
        # A provable upper bound on the coverage of the last three primes prunes hopeless prefixes.
        max_gain=sum(max((v&remaining).bit_count() for v in options) for options in masks[3:])
        if len(good)==24 and remaining.bit_count()-max_gain > -good[0][0]:
            continue
        for a,b,c,hit in inner:
            score=(remaining&~hit).bit_count()
            seen+=1
            if (i,j,k)==(1,0,2):
                fixed_scores.append((score,a,b,c))
            item=(-score, -i,-j,-k,-a,-b,-c)
            if len(good)<24:heapq.heappush(good,item)
            elif item>good[0]:heapq.heapreplace(good,item)
    triples=sorted(fixed_scores)
    result={"limit_exclusive":limit,"distinct_even_shifts":len(shifts),"primes":primes,
            "total_possible_systems":3*17*19*29*31*53,"evaluated_after_proved_upper_bound_pruning":seen,
            "best_rows_score_then_residues":sorted(tuple(-x for x in g) for g in good),
            "fixed_1921_mod_1938_best_triples":triples[:10]}
    path=Path(__file__).resolve().parent/"six-prime-core-62bit.json"
    path.write_text(json.dumps(result,indent=2)+"\n")
    print(result)


if __name__=="__main__":run()
