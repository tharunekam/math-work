"""Exact certificates for additional simple prime factors in the repeated-53 case."""
from fractions import Fraction
from itertools import count
from math import isqrt, prod
import hashlib
import json
from pathlib import Path


CORE = frozenset({3, 5, 7, 13, 127, 211, 421})
OCCUPIED = frozenset({3, 5, 7, 211})


def weight(primes):
    return prod((Fraction(p + 1, p) for p in primes), start=Fraction(1))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def candidates(cutoff, forbidden, occupied):
    """Generate all possible small extras in windows [L,2L), in increasing order."""
    known = set(CORE)
    children = {}
    for j in count(0):
        lower = 2**j
        if lower > cutoff:
            break
        upper = min(2*lower - 1, cutoff)
        # Each distinct simple odd factor of q+1 is smaller than L for odd q
        # in [L,2L), except the endpoint q=2L-1 where q+1 is a power of 2.
        odd_products = {1: ()}
        for p in sorted(known - occupied):
            new = {m*p: factors + (p,) for m, factors in odd_products.items()
                   if 2*m*p <= upper + 1}
            odd_products.update(new)
        found = {}
        for m, factors in odd_products.items():
            odd = m
            while 2*odd <= upper + 1:
                value = 2*odd
                while value < lower + 1:
                    value *= 2
                while value <= upper + 1:
                    q = value - 1
                    if (q not in CORE | {53} | forbidden and q % 3 == 1 and q % 5 != 4
                            and weight(CORE) * Fraction(q+1, q) < 2 and prime(q)):
                        found[q] = factors
                    value *= 2
                odd *= 53
        children.update(sorted(found.items()))
        known.update(found)
    return children


def tail_bound(cutoff, opens):
    """Upper bound from the finite paths and the 2,53-smooth leaf families."""
    first_large_power = 53
    number_of_small_powers = 1
    while first_large_power <= cutoff:
        first_large_power *= 53
        number_of_small_powers += 1
    return (Fraction(cutoff+1, cutoff-1)**opens
            * Fraction(cutoff+1, cutoff-3)**number_of_small_powers
            * Fraction(first_large_power, first_large_power-3))


def certificate(label, cutoff, forbidden, required=(), seed_13=False):
    forbidden, required = frozenset(forbidden), frozenset(required)
    occupied = OCCUPIED | ({13} if seed_13 else set())
    children = candidates(cutoff, forbidden, occupied)
    extras = tuple(children)
    assert required <= set(extras)
    seed_bound = (1+Fraction(1, 2**18))*(1+Fraction(1, 53**32))
    caps = [seed_bound*tail_bound(cutoff, k) for k in range(len(extras)+len(CORE)+1)]
    best = Fraction(0)
    witness = None
    completed = 0

    def visit(i, selected, consumed, w):
        nonlocal best, witness, completed
        if w >= 2:
            return
        if i == len(extras):
            assert required <= selected
            completed += 1
            value = w*caps[len(selected - consumed)]
            if value > best:
                best = value
                witness = sorted(selected - CORE)
            return
        q = extras[i]
        if q not in required:
            visit(i+1, selected, consumed, w)
        factors = set(children[q])
        if factors <= selected and factors.isdisjoint(consumed):
            visit(i+1, selected | {q}, consumed | factors, w*Fraction(q+1, q))

    visit(0, CORE, occupied, weight(CORE))
    assert completed > 0 and best < 2
    return dict(label=label, cutoff=cutoff, forbidden=sorted(forbidden), required=sorted(required),
                seed_supplies_13=seed_13, candidates=list(extras), surviving_finite_sets=completed,
                maximizing_extras=witness, maximum_numerator=best.numerator,
                maximum_denominator=best.denominator, maximum_ceiling_millionths=-(-best*10**6//1))


def main():
    assert weight(CORE) == Fraction(6946816, 3475355)
    assert sum(((p+1) & -(p+1)).bit_length()-1 for p in CORE) == 17
    assert weight(CORE | {3301, 3391}) > 2
    assert weight(CORE | {3391, 6781, 8191}) > 2
    assert 6781+1 == 2*3391 and 16381+1 == 2*8191
    assert 3301+1 == 2*13*127 and pow(2, 6, 13) == 12
    short_witnesses = dict(zip(range(18, 64, 4),
                               (37, 397, 157, 41, 137, 229, 29, 277, 41, 37, 107367629, 8681)))
    for a, q in short_witnesses.items():
        assert prime(q) and pow(2, a, q) == q-1 and q not in CORE | {53}
        assert q % 3 != 1 or q % 5 == 4 or weight(CORE | {q}) >= 2
    rows = [certificate('neither 3301 nor 3391', 131072, {3301, 3391}),
            certificate('8191 absent, 3391 absent', 500000, {8191, 3391}),
            certificate('8191 absent, 6781 absent', 500000, {8191, 6781}, {3391}),
            certificate('8191 absent, 13567 absent', 500000, {8191, 13567}, {3391, 6781}),
            certificate('8191 present, neither 13567 nor 16381', 1000000,
                        {6781, 13567, 16381}, {8191}),
            certificate('3 divides a, 8191 and 53887 absent', 3000000,
                        {8191, 53887}, {3391, 6781, 13567}, seed_13=True)]
    print(json.dumps({'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      'core': sorted(CORE), 'small_a_seed_witnesses': short_witnesses, 'rows': rows}, indent=2))


if __name__ == '__main__':
    main()
