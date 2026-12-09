"""Independent polynomial identities, rational constants, and small-q enumeration."""

from fractions import Fraction as F
from math import isqrt

import sympy as sp


def polynomial_checks():
    p, r, h, ell = sp.symbols("p r h ell")
    A = h * p - ell
    B = h * (p - 1) - ell
    M = p**4 * r**4
    sigma_p = sum(p**j for j in range(5))
    sigma_r = sum(r**j for j in range(5))
    g = B * sigma_p * sigma_r - A * M
    gap = B * p * r - A * (p - 1) * (r - 1)
    residual = B * p**5 + g * (p - 1) * (r - 1) - B
    G = B * sigma_p * r - A * p**4 * (r - 1)
    identities = {
        "pair gap": gap - (A * (p - 1) - ell * r),
        "d versus R": M * gap - B * r**5 - residual,
        "G identity": G * r**4 - B * sigma_p - g * (r - 1),
        "E decomposition": (
            (h**2 - (p + 2) * ell * gap) * M
            - (h**2 * p**4 - B * A * (p - 1) * (p + 2)
               + B * gap * (p + 2)) * r**4
            + (p + 2) * ell * residual
        ),
        "h squared minus V": (
            h**2 * p**4 - B * A * (p - 1) * (p + 2)
            - h**2 * (3 * p**2 - 2 * p)
            - (h * ell * (2 * p - 1) - ell**2) * (p - 1) * (p + 2)
        ),
    }
    for name, expression in identities.items():
        assert sp.Poly(expression, p, r, h, ell).is_zero, name
    return len(identities)


def constants():
    assert F(1, 13) + F(8, 13**2) < F(1, 8)
    assert F(5, 4) * F(8, 7)**4 / 13**2 < F(1, 50)
    assert F(4, 5)**5 < F(49, 100)
    assert F(7, 8)**3 * F(49, 100)**5 > F(3, 5)**8
    assert 1 + F(8, 7 * 13) < F(11, 10)
    assert 1 - F(3, 13**2) > F(9, 10)
    assert F(6, 5) * F(8, 7)**4 < 3
    assert F(12, 5)**3 * F(8, 7)**4 < 27
    assert F(3, 1024**3) + F(3, 64) < F(9, 10)
    assert 3 * F(11, 10)**2 * F(5, 4)**4 < 9
    assert F(6, 5) * (F(5, 4)**6 + F(5, 4)**3) < 7
    assert 5**4 < 1024
    assert F(9, 256) + F(121, 30 * 5) + F(7, 4096) < 1


def primes_below(limit):
    sieve = bytearray([1]) * limit
    sieve[0:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            for n in range(p * p, limit, p):
                sieve[n] = 0
    return [p for p in range(2, limit) if sieve[p]]


def test_quartic(q, p, k):
    # For prime r, this is exactly (k+1)n+(k-1)-k*sigma(n).
    T = (k + 1) * q**9 * p**4
    P = k * sum(q**i for i in range(10)) * sum(p**i for i in range(5))
    D = T - P
    if D <= 0:
        return None

    def residual(r):
        return T * r**4 + k - 1 - P * sum(r**i for i in range(5))

    # The residual divided by r^4 is strictly increasing to D > 0.
    lo, hi = p + 1, p + 1
    while residual(hi) < 0:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if residual(mid) >= 0:
            hi = mid
        else:
            lo = mid + 1
    return lo if residual(lo) == 0 else None


def finite_check():
    # Consequences deliberately weakened to p^3 < 2q^4 and ell < 2q.
    limit = 14000
    assert limit**3 > 2 * 1024**4
    primes = primes_below(limit)
    num_q = num_pairs = 0
    hits = []
    for q in primes:
        if q >= 1024:
            break
        if q % 12 != 1:
            continue
        num_q += 1
        for p in primes:
            if p**3 >= 2 * q**4:
                break
            if p <= q:
                continue
            step = p + q - 1
            h = q * (q - 1) // step + 1
            ell = h * step - q * (q - 1)
            if ell >= 2 * q or h % 2 == 0 or h > q - 4:
                continue
            num_pairs += 1
            k = q - h - 1
            r = test_quartic(q, p, k)
            if r is not None:
                hits.append((q, p, k, r))
    return num_q, num_pairs, hits


if __name__ == "__main__":
    print("identities checked:", polynomial_checks())
    constants()
    print("rational coefficient comparisons: passed")
    q_count, pair_count, hits = finite_check()
    print("Euler primes:", q_count)
    print("quartics tested:", pair_count)
    print("integer roots r > p:", hits)
    assert not hits
