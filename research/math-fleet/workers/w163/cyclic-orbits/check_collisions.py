"""Check the pair-of-triples obstruction, independently of signs or an optimizer."""
from collections import Counter
from itertools import combinations
import json
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def enumerate_pairs(n):
    unused=set(combinations(range(n),3))
    counts=Counter()
    while unused:
        triple=min(unused)
        orbit={tuple(sorted((v+d)%n for v in triple)) for d in range(n)}
        unused-=orbit
        for a,b in combinations(orbit,2):counts[len(set(a)|set(b))]+=1
    return [counts[u] for u in (4,5,6)]


def checks():
    out=[]
    for n in range(6,24):
        b4,b5,b6=enumerate_pairs(n)
        assert 4*b4<=3*n*n and 2*b5<=n**3 and 12*b6<=n**4
        if is_prime(n):
            assert [b4,b5,b6]==[n*(n-1)//2,n*(n-1)*(n-4)//2,n*(n-1)*(n-4)*(n-5)//12]
        out.append({'n':n,'prime':is_prime(n),'B4':b4,'B5':b5,'B6':b6})
    return out

if __name__=='__main__': print(json.dumps(checks(),indent=2))
