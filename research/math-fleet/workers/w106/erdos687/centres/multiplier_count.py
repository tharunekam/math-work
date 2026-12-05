"""Maximize the number of positive multipliers t with d*t <= H and rad(t) | d.

For k distinct support primes, write the support in increasing order q_1,...,q_k.
Replace each q_i by the i-th prime and replace d by the resulting squarefree
primorial. Every exponent vector for t still works, injectively. It suffices
to test all primorials <= H, including 1 for k=0. Ties may have other optima.
"""

from bisect import bisect_right
from itertools import count
from math import gcd, isqrt, prod


def primorial_supports(h):
    """Yield (primorial, support primes) in increasing order through h."""
    if h < 1:
        raise ValueError("H must be a positive integer")
    primes = []
    d = 1
    yield d, tuple(primes)
    for candidate in count(2):
        if d * candidate > h:
            return
        if any(candidate % q == 0 for q in primes if q <= isqrt(candidate)):
            continue
        d *= candidate
        primes.append(candidate)
        yield d, tuple(primes)


def smooth_products(primes, limit):
    """List all products <= limit with prime factors in primes, including 1."""
    products = [1]
    for p in primes:
        additions = []
        for old in products:
            term = old * p
            while term <= limit:
                additions.append(term)
                term *= p
        products.extend(additions)
    return sorted(products)


def count_smooth(primes, limit):
    """Count positive smooth numbers by splitting the primes into two groups."""
    # Unique factorization gives exactly one pair (a,b) for each multiplier.
    # Alternate primes so the group containing 2 does not get all small bases.
    left = smooth_products(primes[::2], limit)
    right = smooth_products(primes[1::2], limit)
    if len(left) > len(right):
        left, right = right, left
    return sum(bisect_right(right, limit // a) for a in left)


def primorial_counts(h):
    return [(d, ps, count_smooth(ps, h // d)) for d, ps in primorial_supports(h)]


def direct_support_size(d):
    """Count distinct prime factors by direct trial division."""
    n, k, f = d, 0, 2
    while f * f <= n:
        if n % f == 0:
            k += 1
            while n % f == 0:
                n //= f
        f += 1
    return k + (n != 1)


def direct_eligible(d, t):
    """Independent test using no prime list or smooth-number enumeration."""
    while t > 1:
        common = gcd(d, t)
        if common == 1:
            return False
        t //= common
    return True


def exhaustive_controls():
    windows = list(range(1, 257)) + [300, 511, 512, 997, 1000, 1024, 2310]
    tested = 0
    for h in windows:
        actual = {}
        by_d = {}
        for d in range(1, h + 1):
            k = direct_support_size(d)
            n = sum(direct_eligible(d, t) for t in range(1, h // d + 1))
            actual[k] = max(actual.get(k, 0), n)
            by_d[d] = n
            tested += 1
        candidates = primorial_counts(h)
        assert actual == {len(ps): n for _, ps, n in candidates}, (h, actual, candidates)
        assert all(by_d[d] == n for d, _, n in candidates), h
    return len(windows), tested


def singleton_classes():
    # H here bounds |d*t|; these are signed multipliers in a two-sided window.
    d = 30
    H = 300
    positive = [t for t in range(1, H // d + 1) if direct_eligible(d, t)]
    signed = tuple(sorted({s * t for t in positive for s in (-1, 1)}))
    omitted = (23, 29, 31)
    assert all(len({t % p for t in signed}) == len(signed) for p in omitted)
    # For P=31#, take c=P/(d*product(F)), so P/gcd(P,c)=d*product(F).
    P = prod((2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31))
    K = d * prod(omitted)
    c = P // K
    assert P // gcd(P, c) == K and K // prod(omitted) == d
    units = [t for t in signed if gcd(P, c + d*t) == 1]
    print(f"Signed illustration: radius={H}, x=31, P={P}, c={c}, K={K}, d={d}, F={omitted}.")
    print(f"T={signed}; max occupancy=1 for every omitted prime; "
          f"guaranteed units={len(signed)-len(omitted)}, observed={len(units)}.")


if __name__ == "__main__":
    windows, checked = exhaustive_controls()
    print(f"Per-support maxima agree at all {windows} tested H, with {checked} positive (H,d) cases.")
    print("H | A(H) | optimizing primorial(s) d and support size k | candidate primorials")
    for h in (10, 100, 10**3, 10**6, 10**9, 10**12, 10**18, 10**24, 10**30):
        results = primorial_counts(h)
        best = max(n for _, _, n in results)
        winners = ", ".join(f"d={d} (k={len(ps)})" for d, ps, n in results if n == best)
        print(f"{h} | {best} | {winners} | {len(results)}", flush=True)
    singleton_classes()
