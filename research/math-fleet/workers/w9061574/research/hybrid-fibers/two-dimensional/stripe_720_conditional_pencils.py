"""Verify phase-dependent prime pencils simultaneously on the 25 old residual cells."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys

from stripe_720_common_pencils import discrete, sieve


def main():
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(1_000_000)
    here = Path(__file__).resolve().parent
    read = lambda n: json.loads((here/n).read_text())
    z = read("stripe-720-conditional-pencils.json")
    ordinary = read("stripe-720-common-pencils.json")
    tree = read("stripe-720-tree-density.json")
    A = int(read("stripe-720-first-fresh.json")["modulus"])
    L = int(read("stripe-720-power-grids.json")["period"])
    centers = {int(q): tuple(sv) for q,sv in ordinary["nonzero_centers"].items()}
    assert z["old_cells"] == [case["anchor"] for case in tree["cases"]]
    anchors = [((k-267)//288,l//720) for k,l in z["old_cells"]]
    assert len(anchors) == 25
    least,primes = sieve(z["primary_prime_bound"])
    base,extra = defaultdict(dict),defaultdict(list)
    for p in primes:
        if p <= 3 or A%p == 0:
            continue
        a,b = pow(2,288,p),pow(3,720,p)
        n,order = p-1,p-1
        while n>1:
            f = least[n]
            while n%f == 0:
                n //= f
            while order%f == 0 and pow(a,order//f,p)==pow(b,order//f,p)==1:
                order //= f
        if order>=2 and least[order]==order and L%order:
            d = discrete(a,b,order,p)
            base[order].setdefault(d,p)
            continue
        if p>z["conditional_prime_bound"]:
            continue
        h = gcd(order,30)
        q = order//h
        if h<=1 or q<2 or least[q]!=q or L%q==0:
            continue
        if pow(a,15*q,p)!=1 or pow(b,6*q,p)!=1:
            continue
        d = discrete(pow(a,h,p),pow(b,h,p),q,p)
        extra[q].append((p,d,a,b,h))
    choices = z["phase_choices"]
    assert sha256(choices.encode("ascii")).hexdigest()==z["phase_choices_sha256"]
    qs = sorted(set(base)|set(extra))
    assert len(qs)==z["coordinate_primes"]
    nbase = sum(len(values) for values in base.values())
    assert nbase==z["ordinary_primary_factors"]
    bit = 0
    minimum_missing = None
    scale = int(z["survival_ceiling_denominator"])
    ceilings = [scale]*len(anchors)
    for q in qs:
        nominal = base.get(q,{})
        directions = [set(nominal) for _ in anchors]
        s,v = centers.get(q,(0,0))
        for p,d,a,b,h in extra.get(q,[]):
            if d in nominal:
                continue
            i = ord(choices[bit])-ord("A")
            bit += 1
            assert 0<=i<len(anchors)
            u0,t0 = anchors[i]
            U = s+q*((u0-s)*pow(q,-1,15)%15)
            T = v+q*((t0-v)*pow(q,-1,6)%6)
            assert U%q==s and T%q==v and (U-u0)%15==0 and (T-t0)%6==0
            phase = pow(a,U,p)*pow(b,T,p)%p
            multiplier = -pow(pow(2,267,p)*phase,-1,p)%p
            assert (1+multiplier*pow(2,267,p)*phase)%p==0
            local = pow(phase,q,p)
            aq,bq = pow(a,q,p),pow(b,q,p)
            assert pow(aq,15,p)==pow(bq,6,p)==1
            ah,bh = pow(a,h,p),pow(b,h,p)
            assert pow(ah,q,p)==pow(bh,q,p)==1
            if d == -1:
                assert ah==1 and bh!=1
            else:
                assert ah!=1 and pow(ah,d,p)==bh
            for j,(u,t) in enumerate(anchors):
                if pow(aq,u,p)*pow(bq,t,p)%p==local:
                    directions[j].add(d)
        for j,ds in enumerate(directions):
            hits = 1+len(ds)*(q-1) if ds else 0
            assert hits<q*q
            missing = q+1-len(ds)
            minimum_missing = missing if minimum_missing is None else min(minimum_missing,missing)
            ceilings[j] = (ceilings[j]*(q*q-hits)+q*q-1)//(q*q)
    assert bit==len(choices)==z["conditional_factors"]
    assert minimum_missing==z["minimum_missing_directions_per_cell"]
    assert list(map(str,ceilings))==z["survival_ceiling_numerators"]
    worst = max(ceilings)
    assert worst==int(z["old_gap_worst_ceiling_numerator"])
    full = 1-(1-Fraction(tree["covered_lower_bound"]))*Fraction(worst,scale)
    assert full==Fraction(z["whole_stripe_guaranteed"])
    print("Prime-coordinate factors, conditional factors, coordinates:",nbase,bit,len(qs))
    print("Maximum remaining fraction of any previous gap:",Fraction(worst,scale))
    print("Whole 720 stripe covered at least:",full)


if __name__ == "__main__":
    main()
