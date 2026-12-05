"""Exhaustively count one-centre certificates for [b+1,b+H] modulo P.

Run with Python 3.10+ and no third-party dependencies. A centre is any integer
inside the window. The modulus is the primorial P, K=P/gcd(P,c), and d runs
through all divisors of K. Each nonempty subset T of the in-window, nonzero
d-smooth signed multipliers is tested against the unweighted row-capacity sum.
"""
from collections import Counter
from dataclasses import asdict, dataclass
from functools import cache
from itertools import combinations
from math import gcd, prod
import json


def powerset(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def primes_to(x):
    return tuple(n for n in range(2, x + 1)
                 if all(n % k for k in range(2, n)))


def smooth(t, d):
    n = abs(t)
    while n != 1:
        common = gcd(n, d)
        if common == 1:
            return False
        n //= common
    return True


@dataclass(frozen=True)
class Choice:
    d: int
    F: tuple
    T: tuple
    capacity: int
    symmetric: bool
    full: bool


def successful_choices(factors, offset, length):
    """Only depends on the primes of K and the centre's offset from b+1."""
    K = prod(factors)
    for F in powerset(factors):
        d = K // prod(F)
        # Every feasible |t| is at most H-1 because d>=1 and c is in the window.
        pool = tuple(t for t in range(-length + 1, length) if t
                     and 0 <= offset + d * t < length and smooth(t, d))
        for T in powerset(pool):
            if not T:
                continue
            capacity = sum(max(Counter(t % p for t in T).values()) for p in F)
            if capacity < len(T):
                yield Choice(d, F, T, capacity, set(T) == {-t for t in T},
                             len(T) == len(pool))


def count(x, length):
    primes = primes_to(x)
    P = prod(primes)
    starts = set()
    symmetric_starts = set()
    full_pool_starts = set()
    asymmetric_omitted = {}
    unit_starts = {b for b in range(P)
                   if any(gcd(b + i, P) == 1 for i in range(1, length + 1))}
    checked = 0

    @cache
    def choices(factors, offset):
        return tuple(successful_choices(factors, offset, length))

    for c in range(P):
        K = P // gcd(c, P)
        factors = tuple(p for p in primes if K % p == 0)
        assert prod(factors) == K
        for offset in range(length):
            b = (c - offset - 1) % P
            for choice in choices(factors, offset):
                checked += 1
                starts.add(b)
                # Lift the centre into this representative window, including intervals
                # crossing a period boundary. Different t denote different integers.
                lift = b + 1 + offset
                sites = tuple(lift + choice.d * t for t in choice.T)
                assert all(b + 1 <= n <= b + length for n in sites)
                units = [n for n in sites if gcd(n, P) == 1]
                assert len(units) >= len(sites) - choice.capacity > 0
                if choice.symmetric:
                    symmetric_starts.add(b)
                elif choice.F and b not in asymmetric_omitted:
                    asymmetric_omitted[b] = dict(center=lift, K=K, **asdict(choice),
                                                  sites=sites, units=units)
                if choice.full:
                    full_pool_starts.add(b)
    assert starts <= unit_starts
    actual_misses = sorted(unit_starts - starts)
    report = dict(x=x, P=P, H=length, starts=len(starts),
                  windows_with_a_unit=len(unit_starts),
                  unit_windows_missed=len(actual_misses),
                  asymmetric_only=len(starts - symmetric_starts),
                  needs_proper_subset=len(starts - full_pool_starts),
                  successful_certificates_checked=checked)
    if actual_misses:
        b = actual_misses[0]
        report['first_missed_unit_window'] = dict(
            b=b, units=[z for z in range(b+1, b+length+1) if gcd(z, P) == 1])
    upgraded = sorted(asymmetric_omitted.keys() - symmetric_starts)
    if upgraded:
        b = upgraded[0]
        report['asymmetric_example_with_omitted_prime'] = dict(b=b, **asymmetric_omitted[b])
    return report


if __name__ == '__main__':
    for x in (2, 3, 5, 7, 11):
        for length in range(1, 9):
            print(json.dumps(count(x, length), separators=(',', ':')))
