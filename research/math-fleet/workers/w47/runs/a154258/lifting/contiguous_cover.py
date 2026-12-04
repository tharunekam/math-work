"""Certify that no congruence covering for A154258 uses only primes through 199."""
from fractions import Fraction
from math import gcd, lcm
import argparse
import json

from period_sieve import distinct_factors, period, prime_table


def peel(primes):
    remaining = set(primes)
    periods = {p: period(p, [2] + primes) for p in primes}
    # It suffices to consider packs sharing a period prime power. Other
    # packs could also be removed when the displayed union bound succeeds.
    powers = set()
    for size in periods.values():
        for ell in distinct_factors(size, [2] + primes):
            q = ell
            while size % q == 0:
                powers.add(q)
                q *= ell
    steps = []
    while True:
        best = None
        for power in sorted(powers):
            cut = {p for p in remaining if periods[p] % power == 0}
            if not cut:
                continue
            stride = lcm(6, *(periods[p] for p in remaining - cut))
            cost = sum(Fraction(2*gcd(stride, periods[p]), periods[p]) for p in cut)
            if cost < 1 and (best is None or max(cut) > max(best[1])):
                best = power, cut, stride, cost
        if best is None:
            return sorted(remaining), steps
        power, cut, stride, cost = best
        steps.append(dict(primes=sorted(cut), stride=stride, cost=str(cost)))
        remaining -= cut


def core_certificate(core, parity, width=48):
    # Bit i records the actual ordered index pair, including multiplicities
    # of equal shifts. This does not affect existential coverage.
    fib = [0, 1]
    for _ in range(width):
        fib.append(sum(fib[-2:]))
    pairs = [(fib[s], fib[t]) for s in range(2, width+2) for t in range(2, width+2)
             if (fib[s] % 2 or fib[t] % 2) and (fib[s]+fib[t]**2) % 2 != parity]
    masks = {}
    for p in core:
        bins = [0] * p
        for idx, (u, v) in enumerate(pairs):
            bins[(u+v*v) % p] |= 1 << idx
        masks[p] = bins
    nodes = leaves = 0

    def cover_exists(active, primes):
        nonlocal nodes, leaves
        nodes += 1
        if not active:
            return True
        size = active.bit_count()
        peaks = {p: max((x & active).bit_count() for x in masks[p]) for p in primes}
        upper = sum(peaks.values())
        if upper < size:
            leaves += 1
            return False
        q = max(primes, key=peaks.get)
        capacity = upper - peaks[q]
        rest = [p for p in primes if p != q]
        for x in masks[q]:
            left = active & ~x
            if left.bit_count() <= capacity and cover_exists(left, rest):
                return True
        return False

    possible = cover_exists((1 << len(pairs))-1, core)
    assert not possible
    return dict(parity=parity, index_range=[2,width+1], pairs=len(pairs), nodes=nodes,
                capacity_leaves=leaves, covering_exists=False)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound', default=199, type=int)
    parser.add_argument('--width', default=48, type=int)
    args = parser.parse_args()
    primes = prime_table(args.bound)[1:]
    core, steps = peel(primes)
    results = [core_certificate(core, parity, args.width) for parity in (0, 1)]
    print(json.dumps(dict(bound=args.bound, odd_prime_count=len(primes), core=core,
                          peeling=steps, certificates=results), indent=2))
