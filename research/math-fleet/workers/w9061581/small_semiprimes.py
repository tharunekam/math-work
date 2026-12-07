"""Verify all squarefree base-10 semiprime candidates with smaller prime at most 97."""
from functools import cache
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path

data = json.loads(Path(__file__).with_name("small_semiprime_factors.json").read_text())
repunit = data["repunit_factors"]
certificates = data["prime_certificates"]


def small_factors(n):
    result = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            result.append((p, exponent))
        p += 1
    if n > 1:
        result.append((n, 1))
    return result


@cache
def prove_prime(q):
    if q < 10000:
        assert q >= 2 and all(q % j for j in range(2, isqrt(q) + 1))
        return
    a, factors = certificates[str(q)]
    verify_factors(q - 1, factors)
    assert pow(a, q - 1, q) == 1
    assert all(pow(a, (q - 1) // p, q) != 1 for p, _ in factors)


def verify_factors(value, factors):
    assert all(p >= 2 and e >= 1 for p, e in factors)
    assert len({p for p, _ in factors}) == len(factors)
    assert prod(p ** e for p, e in factors) == value
    for p, _ in factors:
        prove_prime(p)


def order_two(q):
    factors = small_factors(q - 1) if q < 10000 else certificates[str(q)][1]
    order = q - 1
    for p, _ in factors:
        while order % p == 0 and pow(2, order // p, q) == 1:
            order //= p
    return order


def verify():
    stats = dict(pairs=0, period=0, range=0, sign=0, direct=0)
    expected = [p for p in range(3, 98) if p != 5 and all(p % j for j in range(2, isqrt(p) + 1))]
    assert sorted(map(int, repunit)) == expected
    for p in expected:
        factors = repunit[str(p)]
        verify_factors(10 ** (p - 1) - 1, factors)
        for q, _ in factors:
            if q <= p:
                continue
            n = p * q
            stats["pairs"] += 1
            if pow(10, n - 1, n) != 1:
                continue
            stats["period"] += 1
            d = lcm(order_two(p), order_two(q))
            odd = (n - 1) // ((n - 1) & (1 - n))
            options = []
            while odd < d and 2 * odd <= n - 1:
                options.append(odd)
                odd *= 2
            if not options:
                stats["range"] += 1
                continue
            if d % 2 == 0 and pow(2, d // 2, n) == n - 1:
                assert d // 2 not in options
                stats["sign"] += 1
                continue
            # Divide the binary block of length d in small chunks, summing its one-bits.
            remainder, ones, digits = 1, 0, d
            while digits:
                chunk = min(2048, digits)
                quotient, remainder = divmod(remainder << chunk, n)
                ones += quotient.bit_count()
                digits -= chunk
            assert remainder == 1 and ones not in options
            print("Exact word count:", p, q, d, ones, options)
            stats["direct"] += 1
    assert stats["period"] == sum(stats[k] for k in ("range", "sign", "direct"))
    print("Certified factors and multiplicative orders for smaller primes:", expected)
    print("Counts:", stats)


if __name__ == "__main__":
    verify()
