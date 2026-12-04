"""Replay bounds from FIXED_PRIME_ALPHABET_BARRIER.md and the Hughes residue crosswalk."""
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json


@lru_cache(None)
def tau(n):
    assert n > 0
    t = isqrt(n)
    return 2*sum(n % d == 0 for d in range(1, t+1)) - int(t*t == n)


def examples():
    rows = []
    for ps in [(2,3,5,7,11,13), (2,3,5,7,11,13,17,19,23,29)]:
        assert all(tau(p) == 2 for p in ps)
        m, s = prod(ps), len(ps)
        a, ell = 4, (m-1).bit_length()
        while a < s or 2*(1+a*ell)**s > 2**a:
            a *= 2
        for exponent in [a, 2*a]:
            x = m**(exponent//2)
            n = x*x
            assert n % 360360 == 0 and 2*(1+exponent*ell)**s <= 2**exponent
            d = [1,x-1,x+1,n-1]
            assert len(set(d)) == 4 and all((n-1)%v == 0 for v in d)
            assert gcd(n-1, m) == 1
            rows.append(dict(primes=ps,M=m,a=exponent,L=ell,
                        n_bit_length=n.bit_length(),short_shift_cutoff=2**exponent,
                        two_times_smooth_count_upper_bound=2*(1+exponent*ell)**s,
                        shift_one_factor_identity="n-1=(M^(a/2)-1)*(M^(a/2)+1)"))
    return rows


def crosswalk():
    q=360360*17*19
    assert tau(q)==768
    # 2*tau(gcd(n-k,q)) <= 1536 for every k; any violating shift is <1534.
    spectrum={}
    for t in range(17*19):
        n=360360*t
        bad=next((k for k in range(1,1534) if 2*tau(gcd(n-k,q))>k+2),None)
        spectrum[(143*t)%46189]=bad
    survivors=sorted(r for r,k in spectrum.items() if k is None)
    primary=json.loads((Path(__file__).parent/"HUGHES_RESIDUE_SOURCE.json").read_text())
    assert survivors==primary['surviving_stage1']
    return dict(modulus=q,divisor_count=tau(q),lifts_scored=len(spectrum),
                closed=len(spectrum)-len(survivors),survivors=survivors,
                primary_commit=primary['commit'])


if __name__=="__main__":
    print(json.dumps(dict(construction_examples=examples(),crosswalk=crosswalk()),indent=2))
