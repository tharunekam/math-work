"""Compare accelerated parameter sets with direct enumeration before digit/terminal tests."""
import json
from math import gcd,isqrt
from random import Random
from sextic_parameters_fast import candidate_interiors


def literal(w,b):
    rows=set()
    for c in range(1,isqrt(w)+1):
        step=b//gcd(b,c)
        lim=isqrt(max(0,(w-c*c-b)*b//(2*c)))
        for z in range(step,lim+1,step):
            a=c*z//b
            y,r=divmod(w-2*a*z-c*c,b)
            if r or y<=0 or not y%2:continue
            if min(a*a-y*c,y*z-2*a*c,z*z-2*c*b)<0:continue
            rows.add((c,z,a,(y-1)//2))
    return rows


if __name__=='__main__':
    random=Random(87597)
    cases=[(w,b) for b in range(1,13) for w in range(1,150)]
    cases +=[(random.randrange(1,300000),random.randrange(1,101)) for _ in range(700)]
    count=0
    for w,b in cases:
        ref=literal(w,b);fast=list(candidate_interiors(w,b))
        assert set(fast)==ref and len(fast)==len(ref),(w,b)
        count+=len(ref)
    print(json.dumps(dict(exact_set_comparisons=len(cases),candidate_tuples=count,
                          deterministic_random_seed=87597,all_matched=True)))
