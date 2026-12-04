"""Enumerate possible exceptional primes for the finite-prime lifting argument."""

import argparse
from math import isqrt


def check(bound):
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            count = (bound - p * p) // p + 1
            sieve[p * p :: p] = bytes(count)
    total = 0
    exceptions = {3: [], 5: []}
    for p in range(7, bound + 1, 4):
        if not sieve[p]:
            continue
        total += 1
        for g in exceptions:
            if pow(g, p - 1, p * p) == 1:
                exceptions[g].append(p)
    print(f"bound={bound}, primes_3_mod_4_above_3={total}")
    for g, primes in exceptions.items():
        print(f"base_{g}_Wieferich={primes}")
    print(f"simultaneous={sorted(set(exceptions[3]) & set(exceptions[5]))}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    args = parser.parse_args()
    if args.bound < 5:
        parser.error("bound must be at least 5")
    check(args.bound)
