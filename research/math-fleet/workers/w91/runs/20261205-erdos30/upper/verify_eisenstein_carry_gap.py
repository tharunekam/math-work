#!/usr/bin/env python3
"""Exact finite checks for the Eisenstein carry obstruction. Standard library only."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, isqrt, lcm, prod
import json


def norm(x, y):
    return x * x - x * y + y * y


def representation(n):
    if n < 0:
        return None
    for y in range(isqrt(4 * n // 3) + 1):
        square = 4 * n - 3 * y * y
        z = isqrt(square)
        if z * z == square and (z + y) % 2 == 0:
            x = (z + y) // 2
            assert norm(x, y) == n
            return [x, y]
    return None


def factors(n):
    result = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            n //= d
            result[d] = result.get(d, 0) + 1
        d += 1
    if n > 1:
        result[n] = 1
    return result


def inert_witness(n):
    return next((p, e) for p, e in factors(n).items() if p % 3 == 2 and e % 2)


def near_norm(k, expected):
    m = k - 1
    result = {}
    for sign, key in [(-1, "below"), (1, "above")]:
        d = 0
        while (rep := representation(m + sign * 3 * d)) is None:
            d += 1
        result[key] = [m + sign * 3 * d, rep]
    assert min(m - result["below"][0], result["above"][0] - m) == 3 * expected
    result["inert_certificates"] = [
        [n, *inert_witness(n)] for n in range(result["below"][0] + 3, result["above"][0], 3)
    ]
    result["forced_carries_classes"] = expected
    return result


def residue_norm(a):
    counts = [sum(x % 3 == c for x in a) for c in range(3)]
    return norm(counts[0] - counts[2], counts[1] - counts[2])


def test_cycle(k):
    m = k * (k - 1) + 1
    minimum = None
    cases = 0
    for a in combinations(range(m), k):
        counts = Counter((x - y) % m for x in a for y in a if x != y)
        u = sum(abs(counts[d] - 1) for d in range(1, m))
        j2 = sum(counts[d] - 1 for d in range(3, m, 3))
        assert j2 % 2 == 0
        j = j2 // 2
        assert residue_norm(a) == k - 1 + 3 * j
        assert 4 * abs(j) <= u
        minimum = min(minimum, u) if minimum is not None else u
        cases += 1
    assert cases == comb(m, k)
    return {"subsets": cases, "minimum_L1_defect": minimum}


def test_intervals():
    rulers = 0
    tests = 0
    carries = 0
    multi = 0
    for k in range(2, 8):
        for a in combinations(range(15), k):
            d = max(a) - min(a)
            positive = {y - x for x, y in combinations(a, 2)}
            if len(positive) != comb(k, 2):
                continue
            rulers += 1
            sums = {x + y: (x, y) for x, y in combinations_with_replacement(a, 2)}
            assert len(sums) == comb(k + 1, 2)
            seen = set()
            moduli_with_carry = 0
            base = k * (k - 1) + 1
            for m in range(3, max(base + 37, 2 * d + 1), 6):
                if m <= d:
                    continue
                tests += 1
                shift = (m - base) // 2
                pairs = [(v, m - v) for v in range(1, (m + 1) // 2)]
                doubled = [v for v, w in pairs if v in positive and w in positive]
                absent = [v for v, w in pairs if v not in positive and w not in positive]
                r = len(doubled)
                delta = sum(v % 3 == 0 for v in doubled) - sum(v % 3 == 0 for v in absent)
                assert len(absent) == r + shift
                assert residue_norm(a) == k - 1 + shift + 3 * delta
                assert r >= max(delta, -delta - shift)
                found = {(lo, sums[t + m]) for t, lo in sums.items() if t + m in sums}
                if found:
                    moduli_with_carry += 1
                assert seen.isdisjoint(found)
                seen.update(found)
                # An interval shorter than m makes both cross differences positive.
                # Repeated marks in one constituent pair leave a single matching.
                mapped = []
                for (a0, a1), (b0, b1) in found:
                    assert a1 < b0
                    canonical = lambda z: min(z, m - z)
                    classes = {canonical(b0 - a0), canonical(b1 - a0)}
                    assert len(classes) == (2 if a0 != a1 and b0 != b1 else 1)
                    mapped.extend(classes)
                assert sorted(mapped) == doubled
                carries += len(found)
            multi += int(moduli_with_carry >= 2)
    return {"Sidon_subsets_of_0_through_14": rulers, "ruler_modulus_tests": tests,
            "distinct_carry_pair_occurrences": carries, "rulers_with_carries_at_multiple_moduli": multi}


def crt_gap(length):
    x = 3 * length
    inert = [p for p in range(2, x + 1) if p % 3 == 2 and factors(p) == {p: 1}]
    prime_powers = []
    for p in inert:
        power = p
        while power <= x:
            power *= p
        prime_powers.append(power)
    modulus = prod(prime_powers)
    start = modulus + (-pow(3, -1, modulus)) % modulus
    assert modulus <= start < 2 * modulus and (3 * start + 1) % modulus == 0
    for j in range(1, length + 1):
        p, e = inert_witness(3 * j - 1)
        assert (start + j) % p ** e == 0 and (start + j) % p ** (e + 1) != 0
    midpoint_twice = 2 * start + length + 1
    near = midpoint_twice // 2
    rank_minus_one = min((n for n in range(near - 2, near + 4) if n % 3 == 1),
                         key=lambda n: abs(2 * n - midpoint_twice))
    radius = min(rank_minus_one - start, start + length + 1 - rank_minus_one)
    assert radius * 2 >= length - 4
    return {"length": length, "modulus_bits": modulus.bit_length(), "k": rank_minus_one + 1,
            "certified_norm_distance": radius, "forced_natural_modulus_classes": (radius + 2) // 3}


def lcm_gap(length):
    common = lcm(*(3 * j - 1 for j in range(1, length + 1)))
    start, rem = divmod(common * common - 1, 3)
    assert rem == 0
    for j in range(1, length + 1):
        n = 3 * j - 1
        cofactor = 1 + n * (common // n) ** 2
        assert n * cofactor == 3 * (start + j) and gcd(n, cofactor) == 1
        p, e = inert_witness(n)
        assert (start + j) % p ** e == 0 and (start + j) % p ** (e + 1) != 0
    midpoint_twice = 2 * start + length + 1
    near = midpoint_twice // 2
    rank_minus_one = min((n for n in range(near - 2, near + 4) if n % 3 == 1),
                         key=lambda n: abs(2 * n - midpoint_twice))
    radius = min(rank_minus_one - start, start + length + 1 - rank_minus_one)
    assert radius * 2 >= length - 4
    return {"length": length, "lcm_bits": common.bit_length(), "k": rank_minus_one + 1,
            "certified_norm_distance": radius, "forced_natural_modulus_classes": (radius + 2) // 3}


def main():
    report = {
        "near_norms": {str(k): near_norm(k, r) for k, r in [(11, 1), (86, 2), (1193, 3), (1913, 4)]},
        "arbitrary_cyclic_sets": {str(k): test_cycle(k) for k in (2, 5)},
        "intervals": test_intervals(), "elementary_gaps": [crt_gap(j) for j in (2, 4, 8, 16, 32, 64)],
        "lcm_gaps": [lcm_gap(j) for j in (2, 4, 8, 16, 32, 64)], "status": "passed",
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
