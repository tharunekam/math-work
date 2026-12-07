#!/usr/bin/env python3
"""Exact residual-density obstruction for the complete period 4,324,320 pool."""
import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction

PERIOD = 4_324_320
GCD_SHA256 = "2f179f5a826929fba570b9cc672eff0cd50d3ee1773442ef27b80756f9ab2a9c"
# Candidate primes from veljjanoski/erdos203, commit
# f77420a0927b25eb02e36c6d9f77fa2712898d14, primes_full_N4324320.json.
# With --full-gcd the equality to the exact gcd proves completeness independently.
PRIMES = [5,7,11,13,17,19,23,29,31,37,41,43,53,61,67,71,73,79,89,97,109,113,127,131,157,181,193,199,211,241,271,281,313,331,337,353,379,397,421,433,463,521,541,547,577,617,631,661,673,757,859,881,911,937,991,1009,1093,1171,1249,1321,1873,2003,2017,2081,2113,2161,2311,2341,2377,2521,2731,2861,2971,3121,3169,3361,3433,3511,3697,4159,4621,5281,6007,6337,6553,7393,7489,7561,7723,8009,8191,8317,8581,8641,8737,9241,9829,12097,13441,13729,14561,15121,16381,16633,18481,19009,20021,20161,20593,21841,23761,24571,25741,26209,27457,28081,30241,36037,37441,38611,39313,47521,48049,51481,55441,65521,66529,72073,96097,108109,110881,120121,123553,131041,180181,192193,196561,216217,270271,314497,332641,393121,411841,432433,540541,565111,576577,617761,786241,960961,1921921,4324321]

def prime_factors(n):
    factors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors

def order(g, p):
    n = p - 1
    for q in prime_factors(n):
        while n % q == 0 and pow(g, n // q, p) == 1:
            n //= q
    return n

def cut_term(p):
    e = math.lcm(order(2, p), order(3, p))
    i = e // order(6, p)
    d = math.gcd(i, 12)
    # Every translated complement of one mod-3 and one mod-4 class is
    # one translate of this six-element set.
    coarse = [t for t in range(12) if t % 3 != 0 and t % 4 != 0]
    max_count = max(sum(t % d == r for t in coarse) for r in range(d))
    return e, Fraction(d * max_count, e * len(coarse))

def test_pool(period, primes):
    active = [(p, *cut_term(p)) for p in primes if p not in (5, 7)]
    active = [(p, e, b) for p, e, b in active if period % e == 0]
    qs = [q for q in prime_factors(period) if q >= 5]
    values = {}
    for mask in itertools.product([False, True], repeat=len(qs)):
        selected = [q for q, present in zip(qs, mask) if present]
        bound = Fraction()
        for p, e, b in active:
            value = b
            for q in selected:
                if e % q != 0:
                    continue
                index = (p - 1) // e
                if index % q != 0:
                    value *= Fraction(q, q + 1)
                else:
                    value *= Fraction(q * q, q * q - 1)
            bound += value
        values[",".join(map(str, selected)) or "none"] = bound
    best = max(values.values())
    assert best < 1
    return {"period": period, "prime_count": len(active) + 2,
            "masks": {k: str(v) for k, v in values.items()},
            "maximum": str(best), "gap": str(1 - best)}

def verify_pool(full_gcd):
    product = 1
    assert len(set(PRIMES)) == len(PRIMES) == 152
    for p in PRIMES:
        assert prime_factors(p) == [p]
        power = p
        assert pow(2, PERIOD, p) == pow(3, PERIOD, p) == 1
        while pow(2, PERIOD, power * p) == pow(3, PERIOD, power * p) == 1:
            power *= p
        product *= power
    digest = hashlib.sha256(str(product).encode("ascii")).hexdigest()
    assert digest == GCD_SHA256
    if full_gcd:
        assert product == math.gcd((1 << PERIOD) - 1, 3 ** PERIOD - 1)
    return digest

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--full-gcd", action="store_true",
                        help="also compute the common gcd directly; requires no downloaded data")
    args = parser.parse_args()
    digest = verify_pool(args.full_gcd)
    tail = Fraction(1, 128) + sum(Fraction(1, p*p) for p in range(5, 129)
                                 if prime_factors(p) == [p])
    assert tail < Fraction(1, 10)
    assert Fraction(9, 20) * Fraction(38537, 3243240) > Fraction(1, 200)
    # Restriction by e|N is complete for every N dividing the main period.
    subperiods = [55440, 65520, 110880, 166320, 332640, 720720, PERIOD]
    assert all(PERIOD % n == 0 for n in subperiods)
    result = {"gcd_sha256": digest, "direct_full_gcd": args.full_gcd,
              "periods": [test_pool(n, PRIMES) for n in subperiods]}
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()
