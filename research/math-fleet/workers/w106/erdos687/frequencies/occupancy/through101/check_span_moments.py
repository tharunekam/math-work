"""Verify exact changes of the binomial moments at primorial insertions."""
import csv
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMES = [p for p in range(2, 102) if all(p % r for r in range(2, isqrt(p) + 1))]
ORDERS = (2, 3, 4)
TARGETS = (67, 71, 73, 79, 83, 89, 97, 101)


def span_numerators(modulus, prime):
    """Return prime*modulus times the changes in E[binom(K,j)], j=2,3,4.

    The prime must exceed 1 and not divide the old modulus. Prime factors of
    the old modulus must be contained in PRIMES. The checks below cover all
    integer moduli 1..60 and all the requested primorials.
    """
    assert prime in PRIMES and modulus > 0 and modulus % prime
    divisors = [r for r in PRIMES if modulus % r == 0]
    remaining = modulus
    for r in divisors:
        while remaining % r == 0:
            remaining //= r
    assert remaining == 1
    multiplicity = modulus // prod(divisors)

    # With 2 in the old modulus an odd offset has zero weight in any shape
    # containing 0. Other obstructions remain in the ordinary CRT count.
    offsets = range(2, prime, 2) if 2 in divisors else range(1, prime)
    totals = []
    for j in ORDERS:
        total = 0
        for tail in combinations(offsets, j - 1):
            shape = (0,) + tail
            phases = multiplicity
            for r in divisors:
                phases *= r - len({s % r for s in shape})
                if not phases:
                    break
            total += (j * tail[-1] - (j - 1) * prime) * phases
        totals.append(total)
    return tuple(totals)


def direct_histogram(modulus, length):
    """Count unit sites by gcd at every site and starting phase."""
    return Counter(sum(gcd(a + s, modulus) == 1 for s in range(length))
                   for a in range(modulus))


def moment_numerators_from_counts(old, new, prime):
    result = []
    for j in ORDERS:
        old_total = sum(n * comb(k, j) for k, n in old.items())
        new_total = sum(n * comb(k, j) for k, n in new.items())
        result.append(new_total - prime * old_total)
    return tuple(result)


def check_small_moduli():
    checks = 0
    for modulus in range(1, 61):
        for p in (3, 5, 7, 11, 13, 17, 19, 23):
            if modulus % p:
                old = direct_histogram(modulus, p - 1)
                new = direct_histogram(modulus * p, p)
                assert span_numerators(modulus, p) == moment_numerators_from_counts(old, new, p)
                checks += len(ORDERS)
    assert checks == 1269
    return checks


def check_archived_histograms(path):
    bins = defaultdict(dict)
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            cutoff, units, starts = (int(row[k]) for k in ("cutoff", "units", "starts"))
            bins[cutoff][units] = starts
    checks = 0
    for p in (p for p in PRIMES if 7 <= p <= 61):
        modulus = prod(r for r in PRIMES if r < p)
        assert sum(bins[p - 1].values()) == modulus
        assert sum(bins[p].values()) == modulus * p
        assert span_numerators(modulus, p) == moment_numerators_from_counts(bins[p - 1], bins[p], p)
        checks += len(ORDERS)
    assert checks == 45
    return checks



def check_new_moments(path):
    expected_keys = {(p, j) for p in TARGETS for j in ORDERS}
    observed = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            key = (int(row["prime"]), int(row["threshold"]))
            if key in expected_keys:
                assert key not in observed, f"duplicate moment at {key}"
                observed[key] = int(row["scaled_binomial_moment"])
    assert observed.keys() == expected_keys, "missing prime or moment order"
    for p in TARGETS:
        modulus = prod(r for r in PRIMES if r < p)
        values = span_numerators(modulus, p)
        assert values == tuple(observed[p, j] for j in ORDERS), f"moment mismatch at {p}"
        assert all(value > 0 for value in values)
    return len(observed)


def main():
    small = check_small_moduli()
    archived = check_archived_histograms(HERE.parent / "diagonal-occupancy.csv")
    new = check_new_moments(HERE / "prime-steps.csv")
    print(f"{small} direct gcd comparisons, {archived} archived differences, "
          f"and {new} positive primorial moment differences verified.")


if __name__ == "__main__":
    main()
