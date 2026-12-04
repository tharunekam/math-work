"""Compare the optimized branch bound with direct prime-by-prime recursion on small sets."""
import argparse
from functools import lru_cache
import json
from math import isqrt
import subprocess


def direct(height, parity, budget, cap):
    fib = [1,2]
    while fib[-1] < height:
        fib.append(fib[-1] + fib[-2])
    shifts = sorted({s+t*t for s in fib for t in fib if s+t*t <= height
                     and (s%2 or t%2) and (s+t*t)%2 != parity})
    groups = []
    for q in range(3, shifts[-1]-shifts[0]+1, 2):
        if any(q%d == 0 for d in range(2, isqrt(q)+1)):
            continue
        classes = {}
        for i, u in enumerate(shifts):
            classes[u%q] = classes.get(u%q, 0) | (1<<i)
        groups.append(tuple(mask for mask in classes.values() if mask.bit_count()>cap))

    @lru_cache(None)
    def rec(i, remaining, uncovered):
        if uncovered.bit_count() <= remaining*cap:
            return True
        if remaining == 0 or i == len(groups):
            return False
        if rec(i+1, remaining, uncovered):
            return True
        return any(rec(i+1, remaining-1, uncovered & ~mask) for mask in groups[i])
    return rec(0,budget,(1<<len(shifts))-1)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('binary')
    args=parser.parse_args()
    checked=positive=0
    for height in [50,100,200]:
        for parity in [0,1]:
            for budget in range(9):
                cap=3
                result=json.loads(subprocess.check_output([args.binary,str(height),str(parity),str(budget),str(cap)]))
                expected=direct(height,parity,budget,cap)
                assert result['feasible'] == expected
                checked+=1
                positive+=expected
    print(json.dumps(dict(compared=checked,positive=positive,negative=checked-positive,match=True)))
