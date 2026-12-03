"""Independent finite challenge of the partition proof; not a theorem certificate.

Uses only integer arithmetic and independently implemented truncated Euler products.
No external packages or data, and no Lean/kernel verification is claimed.
"""
from functools import lru_cache
from math import prod
import json


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    ds = [1]
    for p, a in factor(n).items():
        ds = [d * p**k for d in ds for k in range(a + 1)]
    return sorted(ds)


@lru_cache(None)
def mu(n):
    fs = factor(n)
    return 0 if any(a > 1 for a in fs.values()) else (-1) ** len(fs)


def exponent(d, e):
    return mu(d // e) if d % e == 0 else 0


def binom_small(a, r):
    assert a in (-1, 0, 1) and r > 0
    if a == -1:
        return (-1) ** r
    if a == 0 or r > 1:
        return 0
    return 1


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for e in range(minimum, n + 1):
        for rest in partitions(n - e, e):
            yield (e,) + rest


def partition_term(d, counts):
    sign = (-1) ** sum(counts.values())
    return sign * sum(
        prod(binom_small(eps * exponent(d, e), r) for e, r in counts.items())
        for eps in (1, -1)
    )


def euler_coefficient(d, n, eps):
    coefficients = [1] + [0] * n
    for e in range(1, n + 1):
        a = eps * exponent(d, e)
        if a == 1:
            for k in range(n, e - 1, -1):
                coefficients[k] -= coefficients[k - e]
        elif a == -1:
            for k in range(e, n + 1):
                coefficients[k] += coefficients[k - e]
    return coefficients[n]


def main():
    values = []
    counts = dict(partitions=0, paired_divisors=0, high_valuation_vanishings=0,
                  coefficient_reconstructions=0, absent_prime_witnesses=0)
    for n in range(2, 21):
        primes = [p for p in range(2, n + 1) if factor(p) == {p: 1}]
        M = n * prod(primes)
        ds = divisors(M)
        totals = {d: 0 for d in ds}
        for parts in partitions(n):
            counts['partitions'] += 1
            multiplicities = {e: parts.count(e) for e in set(parts)}
            terms = {d: partition_term(d, multiplicities) for d in ds}
            for d in ds:
                totals[d] += terms[d]
            if n >= 5:
                assert sum(p for p in primes if p != 2) > n
                missing = [p for p in primes if p != 2 and all(e % p for e in parts)]
                assert missing, (n, parts)
                counts['absent_prime_witnesses'] += 1
                # Check every valid missing prime, rather than only a chosen one.
                for p in missing:
                    for d in ds:
                        if d % (p * p) == 0:
                            assert terms[d] == 0, (n, parts, p, d)
                            counts['high_valuation_vanishings'] += 1
                        if d % p:
                            assert p * d in terms
                            assert terms[d] == terms[p * d], (n, parts, p, d)
                            assert ((M // d) + (M // (p * d))) % 2 == 0
                            counts['paired_divisors'] += 1
                assert sum((M // d) * terms[d] for d in ds) % 2 == 0
        for d in ds:
            direct = euler_coefficient(d, n, 1) + euler_coefficient(d, n, -1)
            assert totals[d] == direct, (n, d, totals[d], direct)
            counts['coefficient_reconstructions'] += 1
        twice_b = sum((M // d) * totals[d] for d in ds)
        assert twice_b % 2 == 0
        values.append(dict(n=n, M=M, b=twice_b // 2))
    assert [x['b'] for x in values[:3]] == [3, 6, 16]
    print(json.dumps(dict(status='passed', scope='finite independent challenge only',
                         n_range=[2, 20], counts=counts, values=values), indent=2))


if __name__ == '__main__':
    main()
