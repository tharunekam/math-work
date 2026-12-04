"""Exact independent finite replay by factoring p(p-1)+ell to recover u."""
from fractions import Fraction
from hashlib import sha256

from sympy import divisors, isprime, primerange


def run():
    prime_count = inputs = first_power_hits = square_hits = 0
    pairs = []
    for p in primerange(5, 100_000):
        prime_count += 1
        # At p<100 both t signs are possible; ell < u < p/2.
        max_ell = (p - 1) // 2 if p < 100 else 35
        f = (p**5 - 1) // (p - 1)
        for ell in range(1, max_ell + 1, 2):
            inputs += 1
            numerator = p * (p - 1) + ell
            for u in divisors(numerator):
                if not ell < u < (p + 1) // 2:
                    continue
                q = numerator // u - p + 1
                k = p - 1 - u
                if not (p < q < 18*p and q % 12 == 1 and isprime(q) and k >= 3 and k % 2 == 1):
                    continue
                if p >= 100 and ell*p >= 2*q:
                    continue
                pairs.append((p, q, k, ell))
                test = 3*k*f + 4*(k-1)*(q-1)
                first_power_hits += int(test % q == 0)
                square_hits += int(test % (q*q) == 0)
    digest = sha256()
    for row in sorted(pairs):
        digest.update((",".join(map(str, row))+"\n").encode())
    print("p primes:", prime_count)
    print("factored (p,ell) inputs:", inputs)
    print("distinct (p,q,k,ell) candidates:", len(set(pairs)))
    print("candidate SHA-256:", digest.hexdigest())
    print("divisible by q:", first_power_hits)
    print("divisible by q²:", square_hits)
    assert len(pairs) == len(set(pairs)) == 2823 and square_hits == 0


def margins():
    cases = [(1, 1, 1, 3), (3, 1, 5, 7), (1, 3, 15, 17)]
    gaps = []
    for t, j, before, after in cases:
        left = 4*(1-Fraction(j, 2*before))**3
        right = 4*(1-Fraction(j, 2*after))**3
        assert left < t*j < right
        gaps.extend((t*j-left, right-t*j))
    assert min(gaps) == Fraction(313, 9826)
    assert Fraction(133,5600)+Fraction(252,100000) < Fraction(3,100) < min(gaps)
    print("minimum discrete cube gap:", min(gaps))


if __name__ == "__main__":
    margins()
    run()
