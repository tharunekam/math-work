"""Direct enumeration versus the outward-rounded finite pressure bounds."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
from hashlib import sha256
import json

from finite_pressure import best_partition, pass_moment, power_table, Q
from check_dual_pressure import partition


@cache
def upper_exp(e, bits=24):
    # Smallest integer u with (u/2^bits)^den >= 2^num.
    p,d=e.as_integer_ratio()
    target=1<<(d*bits+p)
    lo=0
    hi=1<<(bits+(p+d-1)//d)
    while lo+1<hi:
        x=(lo+hi)//2
        if x**d>=target:
            hi=x
        else:
            lo=x
    return F(hi,1<<bits)


def truth(l):
    U=1<<l
    costs=defaultdict(set)
    for word in product((-1,0,1),repeat=l):
        x=sum(v*(1<<i) for i,v in enumerate(word))
        costs[x%U].add((word.count(1)+int(x<0),word.count(-1)))
    assert len(costs)==U
    def scalar(q,params):
        return max(min(t*p+(1-t)*n for p,n in q) for t in params)
    result=[]
    for q in costs.values():
        candidates={F(0),F(1)}
        for (p,n),(u,v) in combinations(q,2):
            if (p-n)!=(u-v):
                t=F(v-n,p-n-u+v)
                if 0<t<1:
                    candidates.add(t)
        result.append((scalar(q,candidates),min(max(p,n) for p,n in q)))
    return result


def main():
    parts=[]
    partition(F(0),F(1,2),parts)
    assert parts[0][0]==0 and parts[-1][1]==F(1,2)
    assert all(b==c for (_,b),(c,_) in zip(parts,parts[1:]))
    actual={l:truth(l) for l in range(1,9)}
    checks=0
    for tilt in (2,8,12,16):
        vals=best_partition(F(0),F(1,2),2,tilt,8)
        for l,costs in actual.items():
            assert sum(upper_exp(tilt*v) for v,_ in costs)<=vals[l]
            for m in range(l+1):
                assert sum(r>m for _,r in costs) <= vals[l]>>(tilt*m)
                checks+=1
    for d in (2,4,8,16,32,64):
        for t in (1,2,8,12,16):
            table=power_table(t,d)
            assert all(k**d >= (Q**d << (t*i)) for i,k in enumerate(table))
    print(f"{checks} exact comparisons of exceptional counts, plus 32 wordwise suprema through width eight.")


if __name__=='__main__':
    main()
