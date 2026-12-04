"""Minimum new primes for a one-center integer-radius split with seven unchanged centers."""
from pathlib import Path
from itertools import combinations
from math import isqrt,gcd
from array import array
import json
from dyadic import CENTERS,PRIMES

P = Path(__file__).resolve().parent


def profiles(limit):
    least = array('I',range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if least[p] != p:
            continue
        for n in range(p*p,limit+1,p):
            if least[n] == n:
                least[n] = p
    rows = [()]*(limit+1)
    for n in range(2,limit+1):
        p = least[n]
        prev = rows[n//p]
        if p in PRIMES or prev and prev[0] == p:
            rows[n] = prev
        else:
            rows[n] = (p,)+prev
    return rows


def main():
    rows = profiles(4*max(CENTERS))
    results = []
    for root in CENTERS:
        others = [a for a in CENTERS if a!=root]
        best = None
        count = 0
        representative = None
        for d in range(1,root):
            x,y = root-d,root+d
            if x in others or y in others:
                continue
            extra = set(rows[x])|set(rows[y])
            vals = [x+a for a in others]+[y+a for a in others]
            for q in vals:
                extra.update(rows[q])
                if best is not None and len(extra)>best:
                    break
            if best is None or len(extra)<best:
                best = len(extra)
                count = 0
                representative = None
            if len(extra)==best:
                count += 1
                if representative is None:
                    witness = sorted(others+[x,y])
                    real = set().union(*(rows[z] for z in witness),*(rows[a+b] for a,b in combinations(witness,2)))
                    assert real == extra
                    representative = dict(radius=d,added_primes=sorted(extra),vertices=witness,gcd=gcd(*witness))
        results.append(dict(center=root,min_extra_prime_count=best,minimizing_radii=count,witness=representative))
    (P/'one_split.json').write_text(json.dumps(results,indent=2)+'\n')
    print([(r['center'],r['min_extra_prime_count'],r['minimizing_radii']) for r in results])
    print(min(results,key=lambda r:r['min_extra_prime_count']))


if __name__=='__main__':
    main()
