"""Construct a deterministic dyadic certificate for all B_h donors."""
from itertools import combinations_with_replacement
from math import gcd
from random import Random


def tag_differences(seed, h):
    if h < 2 or not seed or list(seed) != sorted(set(seed)) or seed[0] < 0:
        raise ValueError("expected an increasing nonnegative seed and h >= 2")
    old_sums = [sum(t) for t in combinations_with_replacement(seed, h)]
    if len(set(old_sums)) != len(old_sums):
        raise ValueError("seed is not B_h")
    shift = (h + 1) * (seed[-1] + 1)
    tags = {k * shift + sum(t) for k in range(1, h+1)
            for t in combinations_with_replacement(seed, h-k)}
    return shift, sorted({y-x for x in tags for y in tags if x<y})


def verifies(differences, h, p, q):
    if q < 1 or p <= h*q:
        return False
    for d in differences:
        j, r = divmod(q*d, p)
        if (j and r <= q*h) or p-r <= q*h:
            return False
    return True


def certificate(seed, h):
    shift, differences = tag_differences(seed, h)
    a = len(differences)
    low = 16*h*(a+1)
    largest = max(differences, default=0)
    rhs = 8*a*(low+largest+h)
    q = 1
    while q*low**2 < rhs:
        q *= 2
    count = low*q+1
    rng = Random((shift+h)*count+len(seed))
    pos = rng.randrange(count)
    step = rng.randrange(1,count)
    while gcd(step,count) != 1:
        step = 1 if step==count-1 else step+1
    for attempt in range(1,count+1):
        p = low*q+pos
        if verifies(differences,h,p,q):
            return {"h":h, "seed":list(seed), "shift":shift, "differences":a,
                    "L":low, "numerator":p, "dyadic_denominator":q, "attempts":attempt}
        pos = (pos+step) % count
    raise AssertionError("the integer counting bound guarantees a numerator")


def is_bh(row,h):
    vals = [sum(t) for t in combinations_with_replacement(row,h)]
    return len(vals)==len(set(vals))


if __name__ == "__main__":
    from math import lcm
    import json
    checks = []
    for h,seed in [(2,[0,1,4,10]),(3,[0,1,4,13]),(4,[0,1,6,31]),
                   (2,[0,lcm(*range(1,65))]),(3,[0,lcm(*range(1,65))])]:
        c = certificate(seed,h)
        donors = [[0,1], [2,9], [0,1,h+1], [0,1,h+1,(h+1)**2]]
        for b in donors:
            assert is_bh(b,h)
            sites = [c["shift"]+c["numerator"]*x//c["dyadic_denominator"] for x in b]
            assert len(set(sites)) == len(b) and min(sites)>max(seed)
            assert is_bh(seed+sites,h)
        c["direct_donor_checks"] = len(donors)
        checks.append(c)
    print(json.dumps(checks,indent=2))
