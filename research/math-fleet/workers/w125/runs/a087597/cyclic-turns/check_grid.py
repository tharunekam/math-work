"""Check the modular facts for a pair of cyclic rises (or falls)."""
from math import gcd
from itertools import product
import json


def squarefree_part(n):
    out = 1
    p = 2
    while p*p <= n:
        odd = False
        while n%p == 0:
            odd = not odd
            n //= p
        if odd:
            out *= p
        p += 1
    return out*n


def radical(n):
    out = 1
    p = 2
    while p*p <= n:
        if n%p==0:
            out *= p
        while n%p==0:
            n //= p
        p += 1
    return out*n


def grid_replay():
    implications = words = 0
    for n in range(1,10):
        x = 10**n
        kernel_small = squarefree_part(x-1)
        for m in range(1,31):
            q = x**m-1
            assert gcd(x-1,q//(x-1)) == gcd(x-1,m)
            if n*m>9 or m>4:
                continue
            kernel_large = squarefree_part(q)
            for digits in product(range(10),repeat=m):
                total = sum(digits)
                if not total:
                    continue
                words += 1
                u = sum(a*x**i for i,a in enumerate(digits))
                assert (u-total)%(x-1)==0
                if u%kernel_large==0:
                    assert radical(m*total)%kernel_small==0
                    implications += 1
    eligible = []
    for m in range(1,13):
        k=radical(m)
        for p in (2,5):
            if k%p==0:
                k//=p
        if 9*m*k < 111:
            eligible.append(m)
    assert eligible==[1,2,3,4,5,8,10]
    return dict(weighted_grids=words,nonvacuous_divisibility_checks=implications,
                orders_excluded_for_spacing_at_least_three=eligible)


def replay():
    offsets = pairs = forbidden = 0
    for w in range(2,101):
        q = 10**w-1
        kernel = squarefree_part(q) if w<=9 else None
        for j in range(1,w):
            offsets += 1
            g = gcd(w,j)
            m = w//g
            x = 10**j
            assert gcd(q,x+1) == (1 if m%2 else 10**g+1)
            for a in range(1,10):
                for b in range(1,10):
                    pairs += 1
                    d = gcd(a,b)
                    result = d*abs((a//d)**m-(-b//d)**m)
                    common = gcd(q,a+b*x)
                    if result:
                        assert result%common == 0
                    if a != b and 2*j == w:
                        assert abs(a*a-b*b)%common == 0
                    ruled = ((a == b and (m%2 or g == 1)) or 2*j == w)
                    if kernel is not None and w>=3 and ruled:
                        assert (a+b*x)%kernel != 0
                        forbidden += 1
    return dict(separations_checked=offsets,weighted_pairs_checked=pairs,
                directly_excluded_pairs_widths_3_to_9=forbidden,grids=grid_replay())


if __name__ == '__main__':
    print(json.dumps(replay(),sort_keys=True,indent=2))
