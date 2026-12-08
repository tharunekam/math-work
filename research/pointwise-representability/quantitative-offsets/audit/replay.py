"""Integer-only cross-checks of primitive-offset counts and dyadic unions."""
from collections import Counter
from itertools import combinations
from math import isqrt
import json

SHAPES = ((1, 1), (1, 4), (4, 1))


def powers(a, bound):
    t = 1
    while t <= bound:
        yield t
        t *= a


def offsets(bound):
    counts = Counter()
    for l, r in SHAPES:
        for a in powers(9, bound // l):
            for b in powers(25, (bound - l*a) // r):
                counts[l*a+r*b] += 1
    return counts


def all_root_pairs(bound):
    left = {a*b for a in powers(4, bound) for b in powers(9, bound//a)}
    right = {a*b for a in powers(4, bound) for b in powers(25, bound//a)}
    return {u+v for u in left for v in right
            if u+v <= bound and (7-u-v) % 8 in (0,1,2,4,5)}


def norm_indicators(bound):
    # All integer sums x²+y², including zero, direct enumeration.
    via_points = bytearray(bound + 1)
    for x in range(isqrt(bound) + 1):
        for y in range(min(x, isqrt(bound-x*x)) + 1):
            via_points[x*x+y*y] = 1
    # Independent odd valuation sieve.
    primes = bytearray([1]) * (bound + 1)
    for i in range(2, isqrt(bound) + 1):
        if primes[i]:
            primes[i*i::i] = bytes((bound - i*i)//i + 1)
    via_factors = bytearray([1]) * (bound + 1)
    for p in range(3, bound+1, 4):
        if primes[p]:
            power = p
            while power <= bound:
                for m in range(power, bound+1, power):
                    if (m//power) % p:
                        via_factors[m] = 0
                power *= p*p
    assert via_factors == via_points
    return via_points


def check_dyadic(x, cap):
    vals = norm_indicators(2*x)
    shapes = sorted(offsets(cap))
    assert set(shapes) == all_root_pairs(cap)
    zero = next(n for n in range(x+1, x+9) if n%8==7)
    ns = range(zero,2*x+1,8)
    least = Counter()
    first = pairs = union = 0
    for n in ns:
        hits = [t for t in shapes if n >= t and vals[n-t]]
        k = len(hits)
        first += k
        pairs += k*(k-1)//2
        if hits:
            union += 1
            least[hits[0]] += 1
    # Independent construction of event sets by shifting enumerated residuals.
    events = []
    running = 0
    for t in shapes:
        assert cap < x
        # Each byte encodes the event for the next eligible input.
        e = int.from_bytes(vals[zero-t:2*x+1-t:8], 'little')
        assert (e & ~running).bit_count() == least[t]
        running |= e
        events.append(e)
    assert sum(e.bit_count() for e in events) == first
    assert sum((e&f).bit_count() for e,f in combinations(events,2)) == pairs
    assert first-pairs <= union == running.bit_count() == sum(least.values()) <= first
    return dict(x=x, cap=cap, offsets=len(shapes), eligible=len(ns), union=union,
                first_moment=first, sum_pair_intersections=pairs, least={t:least[t] for t in shapes})


def main():
    report = {'census':[], 'dyadic':[]}
    for k in (3,6,12,30,80,160):
        c = offsets(10**k)
        report['census'].append(dict(power_of_ten=k, distinct=len(c),
                                     labeled=c.total(), repeated={t:v for t,v in c.items() if v>1}))
    for x, cap in ((8192,256),(65536,1024),(524288,4096)):
        report['dyadic'].append(check_dyadic(x,cap))
    print(json.dumps(report,sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
