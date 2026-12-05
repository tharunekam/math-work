"""Refine the 2048-bit enclosure by checking the large terminal primes' suppliers."""

from bisect import bisect_right
from functools import lru_cache
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json

from check_terminal_bounds import powers_through, read_pairs
from replay_terminal_openssl import FermatBaseTwo


def primes_through(n):
    sieve = bytearray([1]) * (n+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if sieve[p]]


def balanced_product(xs):
    if len(xs) <= 40:
        return prod(xs)
    mid = len(xs)//2
    return balanced_product(xs[:mid]) * balanced_product(xs[mid:])


def common_multiple(limit):
    powers = []
    for p in primes_through(limit):
        if p == 2:
            continue
        x = p
        while x <= limit//p:
            x *= p
        powers.append(x)
    return 4 * balanced_product(powers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    parser.add_argument("--bits", type=int, default=2040)
    parser.add_argument("--radius", type=int, default=14,
                        help="test terminals with a multiplier below 2^radius")
    args = parser.parse_args()
    if not (100 <= args.bits <= 2048 and 1 <= args.radius <= 24):
        raise ValueError("Parameters exceed the documented 2048-bit envelope")
    rows, summary, digest = read_pairs(args.pairs)
    if summary["bits"] != 2048 or summary["full_capacity"] >= 524288:
        raise ValueError("The initial sieve must force e=262144 in the residual case")
    powers = powers_through(53, 1 << 2048)
    M = 1 << args.bits
    K = bisect_right(powers, M)-1
    # All 2,048-bit terminals, before the additional base-3 test, give this bound on a.
    A = sum(2047-(((powers[v]<<u)-2).bit_length()-1)+u for u,v in rows)
    exponent_multiple = common_multiple(A//2)
    primorial = prod(primes_through(2000))
    fermat = FermatBaseTwo()
    stats = dict(nodes=0, trial_survivors=0, fermat_survivors=0, roots_possible=0)

    def possible_seed(p):
        if p % 4 != 1:
            return False
        if p % 524288 == 1 and pow(53, 262144, p) == p-1:
            return True
        # For a=2t with t odd and t<=A//2, ord_p(2) divides 4t and p-1.
        return pow(2, gcd(p-1, exponent_multiple), p) == 1

    @lru_cache(maxsize=None)
    def possible(p):
        stats["nodes"] += 1
        if possible_seed(p):
            stats["roots_possible"] += 1
            return True
        # Every possible ordinary parent s satisfies s+1=k*p and k is even.
        for k in range(2, M//p+1, 2):
            s = k*p-1
            if s % 3 != 1 or s % 5 == 4 or gcd(s,primorial) != 1:
                continue
            stats["trial_survivors"] += 1
            if fermat.test(s):
                stats["fermat_survivors"] += 1
                if possible(s):
                    return True
        return False

    try:
        if not fermat.lib.BN_set_word(fermat.base,3):
            raise RuntimeError("Cannot set Fermat base")
        filtered = []
        for u,v in rows:
            m = powers[v]<<u
            if m <= M and (m-1 == 3 or fermat.test(m-1)):
                filtered.append((m-1,u,v))
        if not fermat.lib.BN_set_word(fermat.base,2):
            raise RuntimeError("Cannot reset Fermat base")
        discarded = []
        easy = raw_path = scoped_path = 0
        for t,u,v in filtered:
            easy += K+1-bisect_right(powers,1<<u)
            if t==3:
                continue
            # If a positive valuation is picked up above t, there is at least one dyadic factor.
            max_extra = max(0, bisect_right(powers, (M-2)//(2*(t-1)))-1)
            charge = v+max_extra
            raw_path += charge
            if t > M//(1<<args.radius) and not possible(t):
                discarded.append({"u":u, "v":v, "charge":charge})
            else:
                scoped_path += charge
    finally:
        fermat.close()
    print(json.dumps({"bits":args.bits,"radius":args.radius,"input_sha256":digest,
                      "envelope_binary_exponent_bound":A, "base_3_survivors":len(filtered),
                      "ordinary_capacity":easy, "path_capacity":raw_path,
                      "unreachable":discarded, "remaining_capacity":scoped_path,
                      "excludes_early_branch":scoped_path<262144, "search_statistics":stats},indent=2))


if __name__ == "__main__":
    main()
