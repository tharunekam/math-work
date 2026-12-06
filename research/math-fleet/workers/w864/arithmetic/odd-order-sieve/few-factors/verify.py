"""Replay the bounded prime-support search using integer complementary product residues."""
from collections import defaultdict
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json

def run(factors):
    rows = []
    for e, group in factors.items():
        e = int(e)
        if gcd(e, 6) != 1:
            continue
        for value in group:
            q = int(value)
            if q % 24 == 1 and e % q:
                assert pow(3, e, q) == 1
                assert all(pow(3, t, q) != 1 for t in range(1, e) if e % t == 0)
                rows.append((e, q))
    assert len({q for _,q in rows}) == len(rows)
    rows.sort(reverse=True)
    results = []
    n = len(rows)
    for a, (e, p) in enumerate(rows):
        bins = [defaultdict(list) for _ in range(3)]
        units = [i for i in range(a+1,n) if gcd(rows[i][1],e)==1]
        for i in units:
            bins[1][rows[i][1] % e].append((i,))
        for i,j in combinations(units,2):
            bins[2][(rows[i][1]%e)*(rows[j][1]%e)%e].append((i,j))
        # A nonempty solution has at least two different orders. For five
        # prime factors split the four factors after the pivot as 2 plus 2.
        for size in range(2, 6):
            left_count = (size-1)//2
            right_count = size-1-left_count
            for left in combinations(units,left_count):
                prod_left = prod(rows[i][1] % e for i in left) % e
                wanted = pow(2*prod_left,-1,e)
                last = left[-1] if left else a
                for right in bins[right_count].get(wanted,()):
                    if right[0] <= last:
                        continue
                    group=(a,)+left+right
                    order=lcm(*(rows[i][0] for i in group))
                    # Reduce first. Large exact products are only built for the survivors.
                    if 2*prod(rows[i][1] % order for i in group) % order != 1:
                        continue
                    primes=sorted(rows[i][1] for i in group)
                    number=2*prod(primes)
                    assert pow(3,number-1,number)==1
                    root=isqrt(isqrt(number-1))
                    results.append((tuple(primes),root,root**4==number-1))
    return results

if __name__=="__main__":
    base=Path(__file__).resolve().parent
    tables={}
    for name in ("inverse-700","inverse-700-completion"):
        tables.update(json.loads((base.parent.parent/name/"components.json").read_text()))
    got=run(tables)
    receipt=json.loads((base/"receipt.json").read_text())
    wanted={(tuple(sorted(map(int,r["primeFactors"]))),int(r["floorFourthRoot"])) for r in receipt["passing"]}
    assert {(p,k) for p,k,_ in got}==wanted
    print(json.dumps({"eligibleFactors":222,"separateFermatReplays":len(got),"passesByOddFactorCount":[sum(len(p)==i for p,k,b in got) for i in range(6)],"fourthPowerWitnesses":[str(k) for p,k,b in got if b],"originalRootVerdict":None},indent=2))
