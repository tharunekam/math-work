from collections import defaultdict
from functools import lru_cache
from math import gcd, isqrt
import json

@lru_cache(None)
def fiber(n):
    pairs = set()
    for a in range(-isqrt(n), isqrt(n) + 1):
        t = n - a*a
        b = isqrt(t)
        if b*b == t:
            pairs.update(((a,b),(a,-b)))
    return pairs

def mul(z,w):
    a,b = z
    c,d = w
    return (a*c-b*d, a*d+b*c)

limit = 64
units = fiber(1)
assert len(units) == 4
tested = {'coprime_pairs': 0, 'nonempty_product_fibers': 0, 'individual_products': 0, 'empty_product_fibers': 0, 'zero_coefficient_pairs': 0}
for a in range(limit+1):
    for b in range(limit+1):
        if gcd(a,b) != 1:
            continue
        tested['coprime_pairs'] += 1
        tested['zero_coefficient_pairs'] += (a*b == 0)
        representations = defaultdict(set)
        for u in fiber(a):
            for v in fiber(b):
                representations[mul(u,v)].add((u,v))
        assert set(representations) == fiber(a*b)
        tested['nonempty_product_fibers' if representations else 'empty_product_fibers'] += 1
        for z,reps in representations.items():
            tested['individual_products'] += 1
            assert len(reps) == 4
            x,y = min(reps)
            orbit = {(mul(x,k), mul(y,(k[0],-k[1]))) for k in units}
            assert orbit == reps
print(json.dumps({'bound_on_each_coefficient': limit, **tested},indent=2))
