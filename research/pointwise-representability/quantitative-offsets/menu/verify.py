"""Independent certificate for ten shifted first exponents. Python standard library only."""
from collections import Counter
from math import gcd, lcm, prod
import json

SHIFTS = (0, 3, 4, 5, 6, 7, 9, 10, 12, 13)
PREFIX = (7, 11, 19, 547)


def factor(value):
    n = value
    factors = {}
    k = 2
    while k*k <= n:
        while n % k == 0:
            factors[k] = factors.get(k, 0) + 1
            n //= k
        k = 3 if k == 2 else k+2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    assert value == prod(p**v for p,v in factors.items())
    return factors


def subgroup(g,p):
    values = {1}
    x = g%p
    while x != 1:
        assert x and x not in values
        values.add(x)
        x = x*g%p
    return values


def verify():
    gaps = sorted({u-v for u in SHIFTS for v in SHIFTS if u>v})
    fs = {h:factor(9**h-1) for h in gaps}
    inert = sorted({p for f in fs.values() for p in f if p%4==3})
    assert inert == list(PREFIX)
    stage = []
    b_period, d_period = 1,18  # after p=3 all b>=2 are free
    assert pow(25,2,9)==4
    for p in PREFIX:
        assert p%4==3 and factor(p)=={p:1}
        assert gcd(b_period*d_period,p)==1
        pos = Counter(pow(9,j,p) for j in SHIFTS)
        repeated = {r for r,count in pos.items() if count>=2}
        rb = subgroup(pow(9,b_period,p),p)
        rd = subgroup(pow(25,d_period,p),p)
        if p != 547:
            # R=(n-beta*25^d)/(alpha*9^b), any field element.
            def blocked(R,s):
                return (R*pow(s,-1,p))%p in repeated
            bad = max(sum(blocked(R,s) for s in rb) for R in range(p))
            available = len(rb)
            phase = 'first exponent'
        else:
            # For every possible scaled second summand z != 0 and
            # normalized target R, count rotations s with R-z*s repeated.
            bad = max(sum((R-z*s)%p in repeated for s in rd)
                      for R in range(p) for z in range(1,p))
            available = len(rd)
            phase = 'second exponent'
        assert bad < available
        quotient_9 = (pow(9,p-1,p*p)-1)//p
        quotient_25 = (pow(25,p-1,p*p)-1)//p
        assert quotient_9 or quotient_25
        stage.append(dict(prime=p,b_period=b_period,d_period=d_period,
                          repeated=sorted(repeated),order_9=len(subgroup(9,p)),
                          rotations_b=len(rb),rotations_d=len(rd),phase=phase,
                          max_bad_rotations=bad,available_rotations=available,
                          quotients=[quotient_9,quotient_25]))
        b_period = lcm(b_period,p*p*(p-1))
        d_period = lcm(d_period,p*p*(p-1))
    assert {p for p in factor(lcm(b_period,d_period)) if p%4==3}=={3,*PREFIX}
    # Directly evaluate the published cutoff and both exceptional base-3 cases.
    bound = prod((2,3,5,7,11,13,17,19,23,29))*150000
    assert bound==970453984500000
    base3_cases = {p:(pow(3,p-1,p*p), (pow(25,p-1,p*p)-1)//p)
                   for p in (11,1006003)}
    assert list(base3_cases.values())==[(1,3),(1,63012)]
    return dict(shifts=SHIFTS,distinct_positions=len(SHIFTS),
                gap_factorizations=fs,inert_gap_primes=inert,stages=stage,
                last_common_period=lcm(b_period,d_period),
                supported_exceptions=len(SHIFTS)-1,published_bound=bound,
                published_bound_to_twenty=str(bound**(2*len(SHIFTS))),
                base3_exceptions_and_q25=base3_cases)


if __name__=='__main__':
    print(json.dumps(verify(),indent=2,sort_keys=True))
