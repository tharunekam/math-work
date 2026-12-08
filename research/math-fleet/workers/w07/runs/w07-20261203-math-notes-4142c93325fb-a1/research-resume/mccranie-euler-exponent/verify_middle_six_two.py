"""Verify the two bounded cases in middle-six-two.md with integer arithmetic."""

from math import isqrt


def primes_up_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for divisor in range(2, isqrt(limit) + 1):
        if sieve[divisor]:
            begin = divisor * divisor
            sieve[begin::divisor] = bytes(1 + (limit - begin) // divisor)
    return [i for i, flag in enumerate(sieve) if flag]


small_primes = primes_up_to(10000)


def prime_q(q):
    for divisor in small_primes:
        if divisor * divisor > q:
            return True
        if q % divisor == 0:
            return False
    # The small-p branch has q < 10000**2 by q**8 < 84*p**14.
    raise ValueError("prime test used outside certified range")


def check(p, q, r, k):
    n = p**6 * q**9 * r**2
    sig = (p**7 - 1) // (p - 1) * ((q**10 - 1) // (q - 1)) * (r*r + r + 1)
    return k * sig == (k + 1) * n + k - 1


def small_p():
    admissible_q = tested_r = 0
    hits = []
    for p in small_primes:
        if p < 5 or p >= 10000:
            continue
        # q > p**(3/2)/3 and u < 2 p**2/q imply u < 6 sqrt(p).
        for u in range(1, min(p - 3, isqrt(36*p) + 1), 2):
            k = p - u - 1
            N = k + 1
            U = N * (p - 1)
            # ell**4 < 4 * 3**14 * p, from ell < sqrt(2)*p**(11/2)/q**(7/2).
            ell_max = isqrt(isqrt(4 * 3**14 * p))
            first_ell = (-U) % u or u
            for ell in range(first_ell, min(ell_max, U-1) + 1, u):
                if not ell % 2:
                    continue
                q = (U + ell) // u
                if q <= p or q % 12 != 1 or 9*q*q <= p**3 or q**8 >= 84*k*k*p**12:
                    continue
                if ell**2 * q**7 >= 2*p**11 or not prime_q(q):
                    continue
                admissible_q += 1
                top = U * (q - 1)
                # The three positive terms bounding d below Lemma 2.
                d_max = k*q*top // (ell*p**6) + (2*N*k*p**7) // q**8 + 2
                first_d = top % ell or ell
                for d in range(first_d, d_max + 1, ell):
                    if not d % 2:
                        continue
                    r = (top-d) // ell
                    if r <= q or q**9 >= 2*N*p**6*r*r:
                        continue
                    tested_r += 1
                    if check(p, q, r, k):
                        hits.append((p,q,r,k))
    return admissible_q, tested_r, hits


def divisors(n):
    for i in range(1, isqrt(n) + 1):
        if n % i == 0:
            yield i
            if i*i != n:
                yield n // i


def large_p():
    tested_triples = tested_divisors = tested_equations = 0
    hits = []
    for E in range(2, 250, 2):
        for ell in range(1, 250 // E + 1, 2):
            for d in range(1, 250 // (E*ell) + 1, 2):
                if E * ell * d >= 250:
                    continue
                tested_triples += 1
                for u in divisors((4-E)*(3-E) + ell):
                    tested_divisors += 1
                    p = u*u*ell*d + 4*(u+1) - E
                    k = p - u - 1
                    if p < 10000 or u % 2 == 0 or k < 3 or k % 2 == 0 or p % 2 == 0:
                        continue
                    U = (k + 1) * (p-1)
                    q, rem = divmod(U+ell,u)
                    if rem or q <= p or q % 12 != 1:
                        continue
                    r, rem = divmod(U*(q-1)-d,ell)
                    if rem or r <= q or r % 2 == 0:
                        continue
                    tested_equations += 1
                    if check(p,q,r,k):
                        hits.append((p,q,r,k))
    return tested_triples, tested_divisors, tested_equations, hits


if __name__ == "__main__":
    small = small_p()
    large = large_p()
    print("p < 10000: admissible (p,u,ell,q), tested r, hits", small)
    print("p >= 10000: (E,ell,d), divisors u, tested equations, hits", large)
    assert not small[-1] and not large[-1]
