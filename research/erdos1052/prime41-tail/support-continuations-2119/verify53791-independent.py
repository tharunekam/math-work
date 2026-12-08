"""Independent exact set-based audit of the 53791 support patterns.

Run this file in the packet subdirectory of the prime41-tail directory containing
source-certificate.json. Only the Python standard library is required.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import json

CUTOFF = 10**12
REPORT_CUTOFF = 10**9
BASE = frozenset((3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191))
ANCHORS = frozenset((1303, 3301, 3361, 8191))
FORCED = frozenset((107581, 131071, 166783, 215161, 262111, 524287,
                    1048573, 4194271, 10747903))
EXPECTED = (
    (524221, 13770751, 88757287),
    (524221, 13770751, 88757287, 564582463),
    (524221, 13770751, 90424351),
    (524221, 13770751, 90424351, 440532991),
    (524221, 13770751, 90424351, 564582463),
    (524221, 13770751, 138589183, 440532991, 564582463),
    (524221, 27540607, 33554167, 90424351, 138589183),
    (524221, 27540607, 33554167, 90424351, 141108223),
    (541363, 13770751, 27540607, 33554167, 141108223),
)


def trial_primes(limit):
    sieve = bytearray([1])*(limit+1)
    for i in range(2, isqrt(limit)+1):
        if sieve[i]:
            progression = range(i*i, limit+1, i)
            sieve[i*i:limit+1:i] = bytes(len(progression))
    return [i for i in range(2, limit+1) if sieve[i]]


def factor(n, trial):
    powers = Counter()
    for p in trial:
        if p*p > n:
            break
        while n % p == 0:
            n //= p
            powers[p] += 1
    if n > 1:
        powers[n] += 1
    return dict(powers)


def catalogue(data):
    assert data["cutoff"] == CUTOFF
    candidates = {r[0] for r in data["prime_candidates"]}
    entries = sorted(candidates | ANCHORS)

    def products(i, remaining):
        yield 1
        for j in range(i, len(entries)):
            p = entries[j]
            if p > remaining:
                break
            for x in products(j+1, remaining//p):
                yield p*x

    forms = set()
    for x in products(0, (CUTOFF+1)//2):
        power_two = 2*x
        while power_two <= CUTOFF+1:
            n = power_two
            while n <= CUTOFF+1:
                if n-1 > 18128:
                    forms.add(n-1)
                n *= 41
            power_two *= 2
    divisors = dict(data["proper_divisors"])
    assert all(1 < d < p and p % d == 0 for p, d in divisors.items())
    assert candidates.isdisjoint(divisors) and forms == candidates | divisors.keys()
    trial = trial_primes(isqrt(CUTOFF+1))
    universe = candidates | BASE
    children = {}
    for p in universe:
        assert factor(p, trial) == {p: 1}
        ordinary = {q: e for q, e in factor(p+1, trial).items() if q not in (2, 41)}
        assert all(e == 1 and q < p and q in universe for q, e in ordinary.items())
        children[p] = frozenset(ordinary)
    assert (len(candidates), len(forms), len(divisors)) == (295, 5072, 4777)
    return children


def audit(children):
    @cache
    def subtree(p):
        return frozenset((p,)).union(*(subtree(q) for q in children[p]))

    def compatible(vertices):
        supplied = {5}
        for p in vertices:
            if not supplied.isdisjoint(children[p]):
                return False
            supplied.update(children[p])
        return True

    universe = frozenset(children)
    exponent = 0
    while 41**exponent <= CUTOFF:
        exponent += 1
    pure = Fraction(8*exponent, CUTOFF) + Fraction(4*41, 40*41**exponent)
    exceptional = Fraction(2**64+1, 2**64)**2
    counters = Counter()
    patterns = []

    def visit(chosen, excluded):
        counters["visited"] += 1
        R = prod(Fraction(p+1, p) for p in chosen)
        if R >= 2:
            counters["over"] += 1
            return
        # Recompute possibilities from scratch at every node. Each prospective
        # subtree must respect the excluded vertices and supplier uniqueness.
        available = {p for p in universe-chosen if subtree(p).isdisjoint(excluded)
                     and compatible(chosen | subtree(p))}
        upper = (pure + Fraction(2*len(chosen | available), CUTOFF-1)
                 + sum(Fraction(1, p-1) for p in available))
        if upper < 1 - R*exceptional/2:
            counters["short"] += 1
            return
        next_prime = min((p for p in available if p <= REPORT_CUTOFF), default=None)
        if next_prime is None:
            counters["unresolved"] += 1
            patterns.append(frozenset(p for p in chosen-BASE if p <= REPORT_CUTOFF))
            return
        visit(chosen | subtree(next_prime), excluded)
        visit(chosen, excluded | {next_prime})

    visit(BASE | subtree(53791), frozenset((41983,)))
    common = frozenset.intersection(*patterns)
    residual = tuple(sorted(tuple(sorted(row-common)) for row in patterns))
    assert common == FORCED | {53791} and residual == EXPECTED
    assert counters == dict(visited=139, over=18, short=43, unresolved=9)
    return {"counts": dict(counters), "additional_forced": sorted(common-{53791}),
            "residual_patterns": residual, "pure_tail_bound": str(pure)}


if __name__ == "__main__":
    path = Path(__file__).resolve()
    raw = (path.parent.parent / "source-certificate.json").read_bytes()
    result = audit(catalogue(json.loads(raw)))
    result.update(checked_prime_candidates=295, checked_proper_divisors=4777,
                  catalogue_cutoff=CUTOFF, pattern_cutoff=REPORT_CUTOFF,
                  arithmetic="exact fractions without endpoint rounding",
                  source_catalogue_sha256=sha256(raw).hexdigest(),
                  verifier_sha256=sha256(path.read_bytes()).hexdigest())
    print(json.dumps(result, indent=2, sort_keys=True))
