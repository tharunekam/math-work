"""Verify exact two-seed interval bounds for the unitary-perfect repeated-53 case."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json


CORE = {3, 5, 7, 13, 127, 211, 421}
SCALE = 1 << 60


def valuation(n, p):
    k = 0
    while n % p == 0:
        k += 1
        n //= p
    return k


def weight(primes):
    return prod((Fraction(p+1, p) for p in primes), start=Fraction(1))


def components(primes):
    blocks = []
    for p in sorted(primes):
        joined = [block for block in blocks if any((p+1) % q == 0 for q in block)]
        block = {p}.union(*joined)
        blocks = [old for old in blocks if old not in joined] + [block]
    return sorted(blocks, key=min)


def intervals(primes, divisible_by_three):
    blocks = components(primes)
    out = []
    for colors in product((0, 1), repeat=len(blocks)):
        first = set().union(*(block for block, color in zip(blocks, colors) if color))
        second = primes - first
        if 5 not in first or (divisible_by_three and 13 not in first):
            continue
        lower = weight(first)
        upper = 2 / weight(second)
        assert 1 <= lower < upper <= 2
        out.append((lower, upper, int(SCALE*lower), int(SCALE*upper),
                    sum(valuation(p+1, 2) for p in first),
                    sum(valuation(p+1, 2) for p in second),
                    sum(valuation(p+1, 53) for p in first), tuple(sorted(first))))
    return out


def next_a(minimum, divisible_by_three):
    a = minimum
    while a % 4 != 2 or (a % 3 == 0) != divisible_by_three:
        a += 1
    return a


def bound(label, extras, divisible_by_three):
    primes = CORE | set(extras)
    windows = intervals(primes, divisible_by_three)
    min_cost = min(item[4] for item in windows)
    x = 1
    t = 0
    best = None
    first_feasible_t = None
    while True:
        t += 1
        x *= 53
        k = x.bit_length() - 1
        if best is not None and k + min_cost >= best[0]:
            break
        # All endpoints and comparisons are exact. The fixed-point floors only
        # discard pairs whose disjointness is already certified by integers.
        scaled = (x*SCALE) >> k
        for lower, upper, lo, hi, k1, k2, t1, first in windows:
            if scaled < lo or hi < scaled or k < k2 or t < t1:
                continue
            if scaled == lo and x*lower.denominator <= lower.numerator << k:
                continue
            if scaled == hi and x*upper.denominator >= upper.numerator << k:
                continue
            if first_feasible_t is None:
                first_feasible_t = t
            a = next_a(k + k1, divisible_by_three)
            record = (a, t, k, first)
            if best is None or record < best:
                best = record
    return dict(label=label, divides_three=divisible_by_three, required_extra_primes=sorted(extras),
                minimum_a=best[0], first_forest_t=best[1], second_forest_k=best[2],
                minimum_feasible_t=first_feasible_t,
                implied_e_floor=((first_feasible_t+4095)//4096)*4096,
                minimizing_first_seed_known_primes=best[3], colorings=len(windows),
                first_unneeded_t=t, next_k=k)


def main():
    rows = []
    for flag in (False, True):
        rows.append(bound('core', (), flag))
        for extras in [(3301, 8191, 16381, 26407), (3391, 6781, 13567, 53887),
                       (3391, 8191, 13567, 16381), (3391, 8191, 13567, 27127)]:
            if flag and 3301 in extras:
                continue  # its factor 13 would duplicate the first seed's factor 13
            rows.append(bound('four-core alternative', extras, flag))
    for base, extras in [((3391, 6781, 13567, 53887), (107773, 131071)),
                         ((3391, 8191, 13567, 16381), (131071, 430783, 524287)),
                         ((3391, 8191, 13567, 27127, 53887), (None,))]:
        for q in extras:
            rows.append(bound('three-regime alternative', (*base, q) if q else base, True))
    print(json.dumps(dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          core=sorted(CORE), rows=rows), indent=2))


if __name__ == '__main__':
    main()
