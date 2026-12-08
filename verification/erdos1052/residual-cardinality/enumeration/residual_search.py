"""Exact finite search for D*t*prod(p+1) = N*(t-1)*prod(p)."""

from bisect import bisect_left, bisect_right
from itertools import takewhile
from math import gcd, isqrt, prod


def _integer(name, value, lower):
    if type(value) is not int or value < lower:
        raise ValueError(f"{name} must be an integer at least {lower}")


def _validate(numerator, denominator, max_length):
    _integer("numerator", numerator, 1)
    _integer("denominator", denominator, 1)
    _integer("max_length", max_length, 0)


def terminal_bound(numerator, max_length):
    """Return 2*U_M for U_0=N and U_(i+1)=2*M*U_i^2."""
    _integer("numerator", numerator, 1)
    _integer("max_length", max_length, 0)
    u = numerator
    for _ in range(max_length):
        u = 2 * max_length * u * u
    return 2 * u


def binary_exponent_bound(numerator, max_length):
    """Largest nonnegative a satisfying 2^a+1 <= 2*U_M."""
    return (terminal_bound(numerator, max_length) - 1).bit_length() - 1


def _prime(value):
    if value < 2 or value % 2 == 0:
        return value == 2
    return all(value % d for d in range(3, isqrt(value) + 1, 2))


def _binary_targets(lower):
    exponent = (lower - 2).bit_length()
    power = 1 << exponent
    while True:
        yield power + 1
        power *= 2


def _targets(lower, upper, binary):
    if lower > upper:
        return ()
    if binary:
        return takewhile(lambda t: t <= upper, _binary_targets(lower))
    return range(lower, upper + 1)


def _reduce(n, d):
    g = gcd(n, d)
    return n // g, d // g


def search(numerator, denominator, max_length, *, min_t=2, max_t=None,
           binary=False, primes_only=False, distinct=False, allowed=None):
    """Yield (t, sorted tuple) once for every admissible solution.

    All inputs and calculations are integers. With allowed=None, factors
    range over every positive integer (or every prime with primes_only=True).
    With allowed supplied, the domain is exactly those positive integers.
    distinct=True is the mode for finite sets. binary=True requires t=2^a+1.
    min_t and max_t are inclusive. The global bound is never constructed.
    """
    _validate(numerator, denominator, max_length)
    _integer("min_t", min_t, 1)
    if max_t is not None:
        _integer("max_t", max_t, 1)
    domain = None
    if allowed is not None:
        values = tuple(allowed)
        for value in values:
            _integer("allowed factor", value, 1)
        domain = tuple(sorted(set(values)))
        if primes_only:
            domain = tuple(p for p in domain if _prime(p))

    def factors(lower, upper):
        if domain is not None:
            return domain[bisect_left(domain, lower):bisect_right(domain, upper)]
        values = range(lower, upper + 1)
        return filter(_prime, values) if primes_only else values

    def fixed(n, d, t, slots, floor, prefix):
        # Residual product B/A is high/low. Every remaining factor exceeds 1.
        high, low = n * (t - 1), d * t
        gap = high - low
        if gap == 0:
            yield t, prefix
            return
        if gap < 0 or slots == 0:
            return
        lower = max(floor, (low + gap - 1) // gap)
        upper = slots * high // gap - 1
        for p in factors(lower, upper):
            new_n, new_d = _reduce(n*p, d*(p+1))
            yield from fixed(new_n, new_d, t, slots-1, p+int(distinct), prefix+(p,))

    def unknown(n, d, slots, floor, first_t, prefix):
        if d >= n or (max_t is not None and first_t > max_t):
            return
        if slots == 0:
            t, remainder = divmod(n, n - d)
            if remainder == 0 and t >= first_t and (max_t is None or t <= max_t):
                if not binary or ((t-1) & (t-2)) == 0:
                    yield t, prefix
            return
        cutoff = 2*n
        small_end = cutoff if max_t is None else min(max_t, cutoff)
        for t in _targets(first_t, small_end, binary):
            yield from fixed(n, d, t, slots, floor, prefix)
        large_start = max(first_t, cutoff + 1)
        if max_t is not None and large_start > max_t:
            return
        for p in factors(floor, 2*n*slots - 1):
            new_n, new_d = _reduce(n*p, d*(p+1))
            yield from unknown(new_n, new_d, slots-1, p+int(distinct),
                               large_start, prefix+(p,))

    n, d = _reduce(numerator, denominator)
    yield from unknown(n, d, max_length, 2 if primes_only else 1, max(2, min_t), ())


def satisfies(numerator, denominator, t, factors):
    """Check the defining equality directly, independently of the search."""
    factors = tuple(factors)
    return (denominator * t * prod(p+1 for p in factors)
            == numerator * (t-1) * prod(factors))
