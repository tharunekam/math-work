"""Replay the fresh-prime and rank-one integer reference checks used with the Lean sources."""
from collections import defaultdict
from itertools import product
from math import gcd, prod
import json
from pathlib import Path


def three_mod_four_prime(n):
    remaining = n
    divisor = 2
    while divisor*divisor <= remaining:
        if remaining % divisor == 0:
            if divisor % 4 == 3:
                return divisor
            while remaining % divisor == 0:
                remaining //= divisor
        divisor += 1
    if remaining % 4 == 3:
        return remaining
    raise ValueError("no factor three modulo four in "+str(n))


def fresh_primes():
    avoidance = [[],[0],[1],[2,3,5,7],[2,5,7,11],[0,1,3,7]]
    records = []
    for d in range(1,101):
        for prior in avoidance:
            s = prod(max(1,q) for q in prior)
            n = 4*d*s*s-1
            p = three_mod_four_prime(n)
            r = 2*d*s
            assert n%p == 0 and p%4 == 3 and p not in prior
            assert (r*r-d)%p == 0 and r%p != 0
            records.append(dict(d=d,avoid=prior,n=n,p=p))
    examples=[a for a in records if a["d"] in (1,3,7,11,100) and len(a["avoid"])==4][:6]
    return dict(d=[1,100],fixed_avoidance_sets=avoidance,instances=len(records),
                largest_N=max(a["n"] for a in records),largest_prime_produced=max(a["p"] for a in records),
                examples=examples)


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def transform(x,y,z):
    minus=(x[0]-y[0],x[1]-y[1])
    plus=(x[0]+y[0],x[1]+y[1])
    return det(minus,z),det(plus,z)


def coordinate_comparisons():
    points=list(product(range(-3,4),repeat=2))
    groups=defaultdict(list)
    for x in points:
        for y in points:
            difference=(x[0]**2-y[0]**2,x[0]*x[1]-y[0]*y[1],x[1]**2-y[1]**2)
            scale=gcd(*difference)
            if scale:
                if next(k for k in difference if k) < 0:
                    scale=-scale
                key=tuple(k//scale for k in difference)
            else:
                key=None
            groups[key].append((x,y,scale))
    nonparallel=tested=fractional=negative=zero=0
    for key,anchors in groups.items():
        candidates=anchors if key is None else anchors+groups[None]
        for x,y,base in anchors:
            if det(x,y):
                assert len({transform(x,y,z) for z in points}) == len(points)
                nonparallel+=1
            for a,b,scale in candidates:
                u,v=transform(x,y,a),transform(x,y,b)
                assert u[0]**2==v[0]**2 and u[1]**2==v[1]**2
                tested+=1
                zero+=scale==0
                fractional+=bool(base and scale%base!=0)
                negative+=base*scale<0
    return dict(grid_range=[-3,3],sites=len(points),ordered_anchors=len(points)**2,
                nonparallel_anchors_verified_injective=nonparallel,
                all_proportional_ordered_displacement_pair_instances=tested,
                noninteger_rational_scalars=fractional,negative_rational_scalars=negative,
                zero_difference_instances=zero)


if __name__ == "__main__":
    receipts=Path(__file__).resolve().parent.parent/"receipts"
    for filename,data in [("imaginary-inert-fresh-avoidance-samples.json",fresh_primes()),
                          ("rank-one-signed-grid-samples.json",coordinate_comparisons())]:
        assert json.loads((receipts/filename).read_bytes()) == data
        print(filename, data)
