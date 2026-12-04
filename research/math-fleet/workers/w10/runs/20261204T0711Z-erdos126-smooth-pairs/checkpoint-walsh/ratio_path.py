"""Four steps of the two simple split ratios singled out by the integer-radius optimum."""
from pathlib import Path
from math import gcd
from functools import cache
from itertools import combinations
import json

from dyadic import CENTERS,PRIMES
P = Path(__file__).resolve().parent

@cache
def extra_prime_factors(n):
    extra = set()
    for p in PRIMES:
        while n%p==0:
            n//=p
    d=2
    while d*d<=n:
        if n%d==0:
            extra.add(d)
            while n%d==0:
                n//=d
        d+=1 if d==2 else 2
    if n>1:
        extra.add(n)
    return frozenset(extra)


def main():
    start = tuple(CENTERS)
    states = {(start,frozenset()):[]}
    layers = []
    for k in range(5):
        best = min(states,key=lambda s:(len(s[1]),max(s[1],default=0),s[0])) if states else None
        row = dict(n=8+k,states=len(states))
        if best:
            A,new = best
            assert not set().union(*(extra_prime_factors(v) for v in A),*(extra_prime_factors(x+y) for x,y in combinations(A,2)))-new
            row.update(extra_primes=sorted(new),vertices=A,path=states[best])
        layers.append(row)
        if k==4:
            break
        nxt = {}
        for (A,extra),path in states.items():
            for q in (2,3):
                for center in A:
                    left,right=(q-1)*center,(q+1)*center
                    others=[q*v for v in A if v!=center]
                    if left in others or right in others:
                        continue
                    debt=extra
                    for v in others:
                        debt=debt|extra_prime_factors(v+left)|extra_prime_factors(v+right)
                        if len(debt)>4:
                            break
                    if len(debt)>4:
                        continue
                    nums=sorted(others+[left,right]);g=gcd(*nums)
                    B=tuple(v//g for v in nums)
                    nxt.setdefault((B,debt),path+[dict(center=center,denominator=q,next_gcd=g)])
        states=nxt
    (P/'ratio_path.json').write_text(json.dumps(layers,indent=2)+'\n')
    print([(r['n'],r['states'],r.get('extra_primes')) for r in layers])

if __name__=='__main__':
    main()
