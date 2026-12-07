"""All Euler-smallest p^4 r^2 q^9 cases with q < 1024."""

from bisect import bisect_left, bisect_right
from math import isqrt


def primes_up_to(limit):
    prime = bytearray([1]) * (limit+1)
    prime[:2] = bytes(2)
    for d in range(2, isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d] = bytes(1 + (limit-d*d)//d)
    return [n for n in range(2, limit+1) if prime[n]]


def verify():
    # All p^3 < 6 q^4, and 20000^3 > 6*1024^4.
    primes = primes_up_to(20000)
    parameter_count = tested = 0
    hits = []
    for q in primes:
        if q >= 1024:
            break
        if q % 12 != 1:
            continue
        q9 = q**9
        sq = (q*q9-1)//(q-1)
        for k in range(3, q, 2):
            N = k+1
            h = q-N
            A = N*(q-1)
            lo = bisect_right(primes, max(q, A//h))
            hi = bisect_left(primes, (2*A+h-1)//h)
            for p in primes[lo:hi]:
                if p**3 >= 6*q**4:
                    break
                parameter_count += 1
                R = N*p**4*q9
                W = k*((p**5-1)//(p-1))*sq
                L = R-W
                if L <= 0:
                    continue
                r = R//L
                if r <= p or r % 2 == 0:
                    continue
                tested += 1
                if L*r*r == W*(r+1)-(k-1):
                    hits.append((q,p,r,k))
    return parameter_count, tested, hits


if __name__ == "__main__":
    result = verify()
    print("admissible (q,k,p), tested original equations, hits", result)
    assert not result[-1]
