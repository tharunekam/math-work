"""Exhaust product rotation orbits at input denominator 81*487 against output period 486."""
import hashlib
import json
from math import gcd
from pathlib import Path


def component(d):
    m=d*d
    eligible={5*a*a%m for a in range(1,m) if gcd(a,d)==1}
    left=set(eligible)
    rows=[]
    while left:
        start=next(iter(left))
        r=start
        flags=[]
        while True:
            flags.append(r in eligible)
            left.discard(r)
            r=10*r%m
            if r==start:break
        rows.append((start,tuple(flags)))
    rows.sort()
    return rows


def run():
    x,y=81,487
    small,big=x*x,y*y
    mod=small*big
    left,right=component(x),component(y)
    assert len(left)==3 and all(len(w)==729 and all(w) for _,w in left)
    assert len(right)==487 and all(len(w)==486 and all(b==(i%2==0) for i,b in enumerate(w)) for _,w in right)
    rel=gcd(729,486)
    inverse=pow(big,-1,small)
    shift=pow(10,486,mod)
    assert pow(shift,3,mod)==1 and shift!=1
    counts={}
    survivors=[]
    orientations=0
    for a,_ in left:
        for b,_ in right:
            for j in range(rel):
                r=b+big*((a-b)*inverse%small)
                assert r%big==b and r%small==a
                r0,r1,r2=r,r*shift%mod,r*shift*shift%mod
                for i in range(486):
                    x0,x1,x2=100*r0//mod,100*r1//mod,100*r2//mod
                    d0,d1,d2=abs(x0//10-x0%10),abs(x1//10-x1%10),abs(x2//10-x2%10)
                    if d0!=d1 or d0!=d2:
                        counts[i]=counts.get(i,0)+1
                        break
                    r0,r1,r2=10*r0%mod,10*r1%mod,10*r2%mod
                else:
                    survivors.append(r)
                orientations+=1
                b=10*b%big
    assert orientations==3*487*rel
    assert orientations*729==(3*729)*(487*243)
    return dict(input_denominator=81*487,output_denominator_divisor=27*487,input_period=1458,
                necessary_output_period_divides=486,crt_component_moduli=[small,big],crt_component_orbits=[len(left),len(right)],
                relative_rotations=rel,product_orbits=orientations,eligible_remainders=orientations*729,
                first_disagreement_offset_histogram=counts,period_survivor_representatives=survivors,
                largest_prime_487_branch_only=True,full_target_checked=False,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
