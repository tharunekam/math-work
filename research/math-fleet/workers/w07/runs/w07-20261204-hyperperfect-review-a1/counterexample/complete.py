"""Exact search for odd solutions at fixed k and fixed number of distinct primes."""

import argparse
import json
import math
import time
from collections import Counter
from functools import lru_cache

import sympy


@lru_cache(maxsize=65536)
def prime_certificate(p):
    """Certify primality deterministically by trial division or Lucas's criterion."""
    if p < 2:
        return False
    if p < 10**8:
        return all(p % d for d in range(2, math.isqrt(p) + 1))
    factors = certified_factors(p - 1)
    for a in range(2, p):
        if pow(a, p - 1, p) != 1:
            return False
        if all(math.gcd(pow(a, (p - 1) // r, p) - 1, p) == 1 for r in factors):
            return True
    return False


@lru_cache(maxsize=4096)
def certified_factors(n):
    items = tuple((int(p), int(e)) for p, e in sympy.factorint(n).items())
    assert all(e > 0 and prime_certificate(p) for p, e in items)
    assert math.prod(p**e for p, e in items) == n
    return tuple(p for p, _ in items)


def exact_primes(lo, hi):
    """Yield every prime in the inclusive interval by an Eratosthenes sieve."""
    if hi < lo:
        return
    base_hi = math.isqrt(hi)
    base = bytearray(b'\1') * (base_hi + 1)
    base[:2] = b'\0\0'
    for p in range(2, math.isqrt(base_hi) + 1):
        if base[p]:
            base[p*p::p] = bytes((base_hi - p*p) // p + 1)
    primes = [i for i in range(2, base_hi + 1) if base[i]]
    for first in range(lo, hi + 1, 65536):
        last = min(first + 65535, hi)
        block = bytearray(b'\1') * (last - first + 1)
        for p in primes:
            start = max(p*p, ((first + p - 1) // p) * p)
            if start <= last:
                block[start-first::p] = bytes((last-start) // p + 1)
        yield from (first + i for i, flag in enumerate(block) if flag)


def search(k, number_of_primes, least_prime=None):
    assert k > 1 and k % 2 and number_of_primes > 0
    stats = Counter()
    maxima = Counter()
    solutions = set()
    square_residues = {i*i % k for i in range(1, k) if math.gcd(i, k) == 1}

    def can_be_special(p, e, special):
        return not special and e % 4 == 1 and p % 4 == 1 and p % k in square_residues
    started = time.monotonic()

    def inspect(a, sigma, unresolved, last, missing, special, assigned):
        # An unresolved pair (p, floor) represents unknown p^e >= floor.
        stats['nodes'] += 1
        K, L = k*sigma, (k+1)*a
        if not unresolved and not missing:
            if special and K == L+k-1:
                assert a == math.prod(p**e for p, e in assigned)
                assert sigma == math.prod(sum(p**j for j in range(e+1)) for p, e in assigned)
                assert all(prime_certificate(p) for p, _ in assigned)
                solutions.add(tuple(sorted(assigned)))
            return
        if L <= K or math.gcd(a, sigma) != 1:
            return
        V = math.prod(p for p, lower in unresolved)
        W = math.prod(p-1 for p, lower in unresolved)
        if math.gcd(V, sigma) != 1:
            return
        g = K*V-L*W
        assert g != 0

        if not missing and g < 0:
            return
        if missing == 1 and not unresolved:
            stats['last_plain_prime_intervals'] += 1
            # 1+1/q <= sigma(q^e)/q^e < q/(q-1) localizes q to at most k+1 integers.
            delta = L-K
            divisor = K-k+1
            q_min = max(last+1, (divisor+delta-1)//delta)
            q_max = (L-1)//delta
            for q in range(q_min, q_max+1):
                if divisor % q == 0 and sympy.isprime(q) and prime_certificate(q):
                    inspect(a, sigma, ((q, q),), q, 0, special, assigned)
            return
        if missing == 1 and g < 0:
            # Write D=LW-KV>0 and bound q<LW/D for the final unseen prime.
            # If every unresolved p^e>Y, the product bound in COMPLETENESS.md
            # gives D*q>KV-D. Only two consecutive integers can qualify.
            deficit = -g
            q_max = (L*W-1)//deficit
            if q_max <= last:
                return
            numerator = K*sum(V//p for p, _ in unresolved)*(q_max+1) + W*(k-1)
            upper_power = (numerator+deficit-1)//deficit
            stats['last_prime_intervals'] += 1
            maxima['largest_last_prime_bound'] = max(q_max, maxima['largest_last_prime_bound'])
            for p, lower in unresolved:
                power, e = p, 1
                while power <= upper_power:
                    if power >= lower and (e % 2 == 0 or can_be_special(p, e, special)):
                        remaining = tuple((r, max(lim, power+1)) for r, lim in unresolved if r != p)
                        inspect(a*power, sigma*((p*power-1)//(p-1)), remaining, last, 1,
                                special or e % 2 == 1, assigned+((p, e),))
                    power *= p
                    e += 1
            lifted = tuple((p, max(lower, upper_power+1)) for p, lower in unresolved)
            q_min = max(last+1, (K*V-deficit)//deficit+1)
            for q in range(q_min, q_max+1):
                if sympy.isprime(q) and prime_certificate(q):
                    inspect(a, sigma, lifted+((q, q),), q, 0, special, assigned)
            return
        if g < 0:
            upper = (missing*L*W-1)//(-g)
            maxima['largest_sieve_end'] = max(upper, maxima['largest_sieve_end'])
            for q in exact_primes(last+1, upper):
                inspect(a, sigma, unresolved+((q, q),), q, missing-1, special, assigned)
            return
        if not missing and len(unresolved) == 1:
            p, lower = unresolved[0]
            numerator = K + (k-1)*(p-1)
            power, remainder = divmod(numerator, g)
            if remainder or power < lower:
                return
            val, e = power, 0
            while val % p == 0:
                val //= p
                e += 1
            if val == 1 and (e % 2 == 0 or can_be_special(p, e, special)):
                inspect(a*power, sigma*((p*power-1)//(p-1)), (), last, 0,
                        special or e % 2 == 1, assigned+((p, e),))
            return
        weighted_sum = K*sum(V//p for p, lower in unresolved)
        if missing:
            # The actual partial support is strictly deficient, making this bound strict.
            upper_power = (weighted_sum-1)//g
        else:
            upper_power = (weighted_sum+W*(k-1))//g
        maxima['largest_minimum_power_bound'] = max(upper_power, maxima['largest_minimum_power_bound'])
        for p, lower in unresolved:
            power, e = p, 1
            while power <= upper_power:
                if power >= lower and (e % 2 == 0 or can_be_special(p, e, special)):
                    # Select the smallest unresolved prime power uniquely.
                    other = tuple((r, max(lim, power+1)) for r, lim in unresolved if r != p)
                    inspect(a*power, sigma*((p*power-1)//(p-1)), other, last, missing,
                            special or e % 2 == 1, assigned+((p, e),))
                power *= p
                e += 1

    if least_prime is None:
        inspect(1, 1, (), k, number_of_primes, False, ())
    else:
        assert least_prime > k and prime_certificate(least_prime)
        if least_prime < number_of_primes*(k+1):
            inspect(1, 1, ((least_prime, least_prime),), least_prime, number_of_primes-1, False, ())
    return {'k': k, 'distinct_primes': number_of_primes, 'solutions': sorted(solutions),
            'least_prime': least_prime, 'completed': True, 'stats': dict(stats), 'maxima': dict(maxima),
            'seconds': round(time.monotonic()-started, 4)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('distinct_primes', type=int)
    parser.add_argument('k', type=int, nargs='+')
    parser.add_argument('--least-prime', type=int, default=None)
    args = parser.parse_args()
    for value in args.k:
        print(json.dumps(search(value, args.distinct_primes, args.least_prime), sort_keys=True), flush=True)
