"""Large-window independent search for every prime of capacity at least three."""
from collections import Counter
from functools import lru_cache
from math import gcd,prod
from pathlib import Path
import json
from capacity import candidates,compute


def large_primes(values):
    # If p divides three residuals, it divides the gcd of two distinct
    # positive differences anchored at the least of the three offsets.
    divisors=set()
    for i,base in enumerate(values):
        d=[v-base for v in values[i+1:]]
        product=prod(d)
        # P=product(d).  (P mod x²)/x is congruent to P/x modulo x.
        # Its gcd with x contains all factors shared with another difference.
        divisors.update(g for x in d if (g:=gcd(x,(product%(x*x))//x))>1)
    found=set()
    for g in divisors:
        d=2
        while d*d<=g:
            if g%d==0:
                if d%4==3:found.add(d)
                while g%d==0:g//=d
            d+=1 if d==2 else 2
        if g%4==3:found.add(g)
    return sorted(found)


if __name__=='__main__':
    rows={}
    cache={}
    for r in (1,2,3,5,6,7):
        values=candidates(r,160000000000)
        key=tuple(values)
        if key not in cache:
            cache[key]=compute(values,large_primes(values))
        row=cache[key]
        assert row["largest_capacities"][-1][1]>=3
        rows[r]=row
    print(json.dumps(dict(limit=160000000000,scale=[1,4,16,64],rows=rows),indent=2))
