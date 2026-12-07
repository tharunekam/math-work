"""Bounded original-equation check for smallest-four-four.md."""

from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def verify():
    pairs = tested = 0
    hits = []
    for q in range(13, 1024, 12):
        if not prime(q):
            continue
        for h in range(1, q-3, 2):
            N = q-h
            k = N-1
            A = N*(q-1)
            for ell in range((-A) % h or h, (8*q)//7 + 1, h):
                p = (A+ell)//h
                if ell % 2 == 0 or p <= q or not prime(p):
                    continue
                if 7*ell*p**3 >= 8*q**4 or 100*p**5 <= 49*q**6:
                    continue
                pairs += 1
                top = A*(p-1)
                d_max = q**4 // (ell*p**3) + 1
                for d in range(top % ell or ell, d_max + 1, ell):
                    if not d % 2:
                        continue
                    r = (top-d)//ell
                    if r <= p or 8*q*q*r <= 7*p**4 or 100*p**4*r <= 49*q**8:
                        continue
                    tested += 1
                    n = p**4*q**9*r**4
                    sigma = (p**5-1)//(p-1) * ((r**5-1)//(r-1)) * ((q**10-1)//(q-1))
                    if k*sigma == N*n+k-1:
                        hits.append((q,p,r,k))
    return pairs, tested, hits


if __name__ == "__main__":
    result = verify()
    print("admissible (q,h,ell,p), tested equations, hits", result)
    assert not result[-1]
