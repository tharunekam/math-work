"""Independently enumerate the six-factor residual Euler balances, with Python integers.

The bounds, ordering, and 2,3,5 sieve are those of ResidualFiveEnum5911 and
ResidualFiveRange5911. Candidate successors are generated as even divisors
of the current integral coefficient, without traversing long empty intervals.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import time
from collections import Counter
from functools import cache
from pathlib import Path

CASES = [(7, 3), (31, 5), (41, 6), (53, 6)]


def exponent_limit(slots, base):
    envelope = base
    for _ in range(slots):
        envelope = 2 * slots * envelope**2
    return (2 * envelope - 1).bit_length() - 1


@cache
def odd_divisors(n):
    divisors = [1]
    prime = 3
    while prime * prime <= n:
        prev = len(divisors)
        power = 1
        while n % prime == 0:
            power *= prime
            n //= prime
            divisors.extend(divisors[j] * power for j in range(prev))
        prime += 2
    if n > 1:
        divisors += [d*n for d in divisors]
    return divisors


def even_divisors_in_range(value, lower, upper):
    v = (value & -value).bit_length() - 1
    for odd in odd_divisors(value >> v):
        # Compute the first power of two whose odd multiple reaches lower.
        low_power = max(1, ((lower - 1) // odd).bit_length())
        high_power = min(v, (upper // odd).bit_length() - 1)
        for power in range(low_power, high_power + 1):
            yield odd << power


def passes_sieve(p):
    return p % 2 == 1 and (p == 3 or p % 3) and (p == 5 or p % 5)


def prove_prime_by_trial(p):
    return p >= 2 and all(p % q for q in range(2, math.isqrt(p) + 1))


def enumerate_case(N, k, slots, direct):
    start = time.monotonic()
    counts = Counter()
    depths = Counter()
    maximum = (0, None)
    results = []
    limit = exponent_limit(slots, N)

    def visit(a, C, B, lower, prefix, remaining):
        nonlocal maximum
        counts["calls"] += 1
        depths[len(prefix)] += 1
        if B == C:
            results.append((a, prefix))
            return
        if B < C or remaining == 0:
            return
        gap = B - C
        if remaining == 1:
            p, rem = divmod(C, gap)
            if rem == 0 and lower <= p and passes_sieve(p):
                results.append((a, prefix + [p]))
            return
        lo = max(lower, (C + gap - 1) // gap)
        hi = remaining * B // gap - 1
        width = max(0, hi + 1 - lo)
        counts["naive_interval_positions"] += width
        if width > maximum[0]:
            maximum = (width, {"a":a, "prefix":prefix, "lower":lo, "upper":hi})
        if hi < lo:
            return
        if direct:
            candidates = (p for p in range(lo, hi + 1) if B % (p+1) == 0)
        else:
            candidates = (d-1 for d in even_divisors_in_range(B, lo+1, hi+1))
        for p in candidates:
            if passes_sieve(p):
                visit(a, C, B//(p+1)*p, p+1, prefix+[p], remaining-1)

    for a in range(k-1, limit+1):
        visit(a, (1 << a) + 1, (1 << (a+1-k))*N, 3, [], slots)
    checked = []
    for a, ps in sorted(results):
        assert len(ps) <= slots and ps == sorted(set(ps))
        left = ((1 << a)+1)*math.prod(p+1 for p in ps)
        right = (1 << (a+1-k))*N*math.prod(ps)
        assert left == right
        checked.append({"exponent":a, "support":ps, "all_prime":all(prove_prime_by_trial(p) for p in ps)})
    return {"N":N, "k":k, "slots":slots, "max_exponent":limit,
            "eligible_exponents":limit-k+2, "outputs":checked,
            "counts":dict(counts), "calls_by_depth":dict(sorted(depths.items())),
            "max_interval":{"width":maximum[0], "at":maximum[1]},
            "seconds":round(time.monotonic()-start,3)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, choices=[c[0] for c in CASES])
    parser.add_argument("--slots", type=int, default=6)
    parser.add_argument("--direct", action="store_true", help="scan every position in the inclusive reference bounds")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    rows = []
    for N, k in CASES:
        if args.case and N != args.case:
            continue
        record = enumerate_case(N, k, args.slots, args.direct)
        rows.append(record)
        print(json.dumps(record), flush=True)
    args.out.write_text(json.dumps({"algorithm":"direct" if args.direct else "even-divisors",
        "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"cases":rows},indent=2)+"\n")


if __name__ == "__main__":
    main()
