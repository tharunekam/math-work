"""Check exact periodic exclusions for the Mersenne branch of OEIS A226014."""
import json
from collections import Counter
from decimal import Decimal, localcontext
from functools import cache
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path


@cache
def factor(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            factors[p] = factors.get(p, 0) + 1
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


@cache
def order(a, n):
    if n == 1:
        return 1
    assert gcd(a, n) == 1
    exponent = n
    for p in factor(n):
        exponent = exponent // p * (p - 1)
    assert pow(a, exponent, n) == 1
    for p in factor(exponent):
        while exponent % p == 0 and pow(a, exponent // p, n) == 1:
            exponent //= p
    return exponent


def verify_clause(d, p, power, witness):
    assert factor(witness) == {witness: 1}
    assert order(2, witness) == d
    if witness == 5:
        assert p == power == 0
        return
    t = order(10, witness)
    odd = t
    while odd % 2 == 0:
        odd //= 2
    h = order(2, odd)
    if p == 0:
        assert power == 0 and (t % 4 == 0 or gcd(h, d) != 1)
    else:
        assert set(factor(power)) == {p} and h % power == 0


def allowed(e, clauses):
    return all(e % d != 0 or (p != 0 and e % power == 1)
               for d, p, power, _ in clauses)


def weighted_count(period, clauses):
    # For every clause still present in the mask, no satisfied literal has
    # been seen yet. A completed yet unsatisfied clause discards a whole branch.
    moduli = {p: p**v for p, v in factor(period).items()}
    divisors = [{p: p**v for p, v in factor(d).items()} for d, _, _, _ in clauses]
    coords = sorted(moduli, key=lambda p: -sum(p in ds or p == row[1]
                                               for ds, row in zip(divisors, clauses)))
    choices, completed = [], []
    for i, p in enumerate(coords):
        options = Counter()
        for r in range(moduli[p]):
            mask = 0
            for j, (ds, (_, target, power, _)) in enumerate(zip(divisors, clauses)):
                if p in ds and r % ds[p] != 0:
                    continue
                if target == p and r % power == 1:
                    continue
                mask |= 1 << j
            options[mask] += 1
        choices.append(options)
        future = set(coords[i + 1:])
        completed.append(sum(1 << j for j, (ds, row) in enumerate(zip(divisors, clauses))
                             if not future.intersection(ds) and row[1] not in future))

    suffix = [1] * (len(coords) + 1)
    for i in reversed(range(len(coords))):
        suffix[i] = suffix[i + 1] * moduli[coords[i]]

    @cache
    def count(i, mask):
        if mask == 0:
            return suffix[i]
        if i == len(coords):
            return 0
        total = 0
        for active, weight in choices[i].items():
            remaining = mask & active
            if not remaining & completed[i]:
                total += weight * count(i + 1, remaining)
        return total

    return count(0, (1 << len(clauses)) - 1)


def run():
    data = json.loads(Path(__file__).with_name("mersenne_crt_witnesses.json").read_text())
    clauses = data["baseClauses"]
    external = data["independentPrimeFactors"]
    period = lcm(*range(1, 98))
    for d, p, power, q in clauses:
        assert period % d == 0 and (p == 0 or period % power == 0)
        verify_clause(d, p, power, q)
    primes = set()
    for p, q in external:
        assert p not in primes and gcd(p, period) == 1 and factor(p) == {p: 1}
        verify_clause(p, 0, 0, q)
        primes.add(p)

    # Compare the CRT count to independent enumeration of a whole small period.
    small = 720720
    subset = [row for row in clauses if small % row[0] == 0
              and (row[1] == 0 or small % row[2] == 0)]
    brute = sum(allowed(e, subset) for e in range(small))
    assert weighted_count(small, subset) == brute

    base = weighted_count(period, clauses)
    survival = Fraction(base, period)
    for p in primes:
        survival *= Fraction(p - 1, p)
    excluded = 1 - survival
    assert excluded > Fraction(766, 1000)
    for e in range(2, 257):
        if not allowed(e, clauses) or any(e % p == 0 for p in primes):
            n = 2**e - 1
            assert pow(10, n - 1, n) != 1
    with localcontext() as ctx:
        ctx.prec = 24
        print("base period", period, "survivors", base)
        print("verified base clauses", len(clauses), "additional independent primes", len(primes))
        print("small-period direct comparison", len(subset), "clauses", brute, "survivors")
        print("excluded percent", Decimal(100 * excluded.numerator) / Decimal(excluded.denominator))
        print("exact excluded fraction", excluded)


if __name__ == "__main__":
    run()
