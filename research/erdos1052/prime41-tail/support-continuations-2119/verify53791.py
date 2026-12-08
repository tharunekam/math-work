"""Verify the nine low-support patterns on the 53791 arm without 41983.

Uses only exact integer and rational arithmetic. Run beside this packet with
the original source-certificate.json one directory above the script.
"""
from fractions import Fraction
from functools import cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path


CUTOFF = 10**12
DECISION_CUTOFF = 10**9
PRECISION = 10**18
KNOWN = (3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191)
AVAILABLE = (1303, 3301, 3361, 8191)
FORCED = (107581, 131071, 166783, 215161, 262111, 524287, 1048573, 4194271, 10747903)


def ceil(x):
    return -(-x.numerator // x.denominator)


def validate_catalogue(data):
    """Show every possible successor through C is present or demonstrably composite."""
    assert data["cutoff"] == CUTOFF
    candidates = {row[0] for row in data["prime_candidates"]}
    divisors = dict(data["proper_divisors"])
    assert len(candidates) == len(data["prime_candidates"]) == 295
    assert len(divisors) == len(data["proper_divisors"]) == 4777
    assert all(1 < d < p and p % d == 0 for p, d in divisors.items())
    forms = {2**a * 41**b for a in range(1, (CUTOFF + 1).bit_length() + 1)
             for b in range((CUTOFF + 1).bit_length() + 1) if 2**a * 41**b <= CUTOFF + 1}
    for p in sorted(set(AVAILABLE) | candidates):
        forms |= {value*p for value in forms if value*p <= CUTOFF + 1}
    assert {value-1 for value in forms if value-1 > 18128} == candidates | divisors.keys()
    assert not candidates.intersection(divisors)
    return sorted(set(KNOWN) | candidates)


def indices(mask):
    while mask:
        lowest = mask & -mask
        yield lowest.bit_length() - 1
        mask -= lowest


def classify(primes):
    index = {p: i for i, p in enumerate(primes)}
    bit = lambda p: 1 << index[p]
    initial = sum(map(bit, KNOWN))
    children, closure = [], []
    for i, p in enumerate(primes):
        value = p+1
        for special in (2, 41):
            while value % special == 0:
                value //= special
        direct = 0
        for j in range(i):
            if value % primes[j] == 0:
                direct |= 1 << j
                value //= primes[j]
        assert value == 1
        children.append(direct)
        required = 1 << i
        for j in indices(direct):
            required |= closure[j]
        closure.append(required)

    def conflict(included):
        used = bit(5)
        for i in indices(included):
            if used & children[i]:
                return True
            used |= children[i]
        return False

    # An ordinary child can appear in only one ordinary successor.
    descendants = [sum(1 << j for j, roots in enumerate(closure) if roots & (1 << i))
                   for i in range(len(primes))]
    rivals = [sum(1 << j for j, direct in enumerate(children)
                  if j != i and (children[i] & direct)) for i in range(len(primes))]

    def prohibited(included):
        collisions = 0
        for i in indices(included):
            collisions |= rivals[i]
        blocked = 0
        for j in indices(collisions):
            blocked |= descendants[j]
        return blocked

    impossible = sum(1 << j for j, required in enumerate(closure) if conflict(required | initial))
    conflicts_if_included = [prohibited(initial | required) for required in closure]
    all_bits = (1 << len(primes)) - 1
    low = sum(1 << i for i,p in enumerate(primes) if p <= DECISION_CUTOFF)
    chosen = initial | closure[index[53791]]
    blocked = prohibited(chosen) | impossible | descendants[index[41983]]
    assert not (chosen & blocked)
    weights = [(PRECISION+p-2)//(p-1) for p in primes]
    exponent = 0
    while 41**exponent <= CUTOFF:
        exponent += 1
    pure_tail = Fraction(8*exponent, CUTOFF) + Fraction(4*41, 40*41**exponent)

    @cache
    def potential_mass(available):
        return sum(weights[i] for i in indices(available))

    counters = {"visited": 0, "over": 0, "short": 0, "undecided": 0}
    patterns = []

    def visit(included, available, numerator, denominator):
        counters["visited"] += 1
        if numerator >= 2*denominator:
            counters["over"] += 1
            return
        # Small support can anchor at most one large leaf per ordinary vertex.
        nsmall = (included | available).bit_count()
        tail = ceil(PRECISION*(pure_tail + Fraction(2*nsmall, CUTOFF-1)))
        denominator2 = (2*denominator) << 128
        required = PRECISION*(denominator2-numerator*(2**64+1)**2)//denominator2
        if potential_mass(available) + tail < required:
            counters["short"] += 1
            return
        decision = available & low
        if not decision:
            counters["undecided"] += 1
            patterns.append(tuple(primes[i] for i in indices(included & low & ~initial)))
            return
        i = (decision & -decision).bit_length()-1
        added = closure[i] & ~included
        assert added & available == added
        visit(included | added, available & ~(added | conflicts_if_included[i]),
              numerator*prod(primes[j]+1 for j in indices(added)),
              denominator*prod(primes[j] for j in indices(added)))
        visit(included, available & ~descendants[i], numerator, denominator)

    visit(chosen, all_bits & ~(chosen | blocked),
          prod(primes[i]+1 for i in indices(chosen)), prod(primes[i] for i in indices(chosen)))
    assert len(patterns) == len(set(patterns)) == 9
    common = set.intersection(*(set(row) for row in patterns))
    assert common == {53791, *FORCED}
    return {"catalogue_cutoff": CUTOFF, "pattern_cutoff": DECISION_CUTOFF,
            "unit": PRECISION, "counts": counters, "given_present": 53791,
            "given_absent": 41983, "additional_forced": sorted(common-{53791}),
            "residual_patterns": sorted(sorted(set(row)-common) for row in patterns),
            "pure_tail_bound": str(pure_tail)}


def main():
    catalogue = Path(__file__).resolve().parent.parent / "source-certificate.json"
    raw = catalogue.read_bytes()
    result = classify(validate_catalogue(json.loads(raw)))
    result["source_catalogue_sha256"] = sha256(raw).hexdigest()
    result["verifier_sha256"] = sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
