"""Check the stability bound without any injectivity assumption on labels."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from math import gcd, isqrt
import json
from pathlib import Path
from random import Random

from check_four_mark_fingerprints import CASES, primes_through, verify


def large_gap_primes(forms, cutoff, baseline):
    trial = primes_through(isqrt(max(gap for gap, _, _ in forms)))
    counts = Counter()
    for gap, _, _ in forms:
        n = gap
        for p in trial:
            if p*p > n:
                break
            if n % p == 0:
                if p > cutoff and p != baseline:
                    counts[p] += 1
                while n % p == 0:
                    n //= p
        if n > cutoff and n != baseline:
            counts[n] += 1
    return counts


def root_counts(forms, p, small):
    inverse = None
    if small:
        inverse = [0, 1]
        for a in range(2, p):
            inverse.append(-(p//a)*inverse[p%a] % p)
    free = 0
    roots = Counter()
    for gap, a, b in forms:
        if gap % p == 0 or (a % p == 0 and b % p == 0):
            free += 1
        elif a % p:
            reciprocal = inverse[a % p] if small else pow(a, -1, p)
            roots[-b*reciprocal % p] += 1
    return free, max(roots.values(), default=0)


def exponent_column_bound(xs, p):
    columns = defaultdict(Counter)
    for x in xs:
        columns[x % (p-1)][x % p] += 1
    return sum(max(values.values()) for values in columns.values())


def coprime_quartets(xs, p):
    # Each input point participates in at most one pair below. Within a
    # residue, pair opposite parities first to limit common factors of 2.
    residue = defaultdict(list)
    for x in xs:
        residue[x % p].append(x)
    gaps = []
    for values in residue.values():
        even = [x for x in values if x % 2 == 0]
        odd = [x for x in values if x % 2]
        matched = min(len(even), len(odd))
        rest = even[matched:] + odd[matched:]
        pairs = list(zip(even, odd)) + list(zip(rest[::2], rest[1::2]))
        for x, y in pairs:
            gap = abs(x-y)
            assert gap > 0 and gap % p == 0
            while gap % p == 0:
                gap //= p
            gaps.append(gap)
    Random(p).shuffle(gaps)
    gaps.sort(key=lambda d: d % 2)
    blocks = 0
    while len(gaps) >= 2:
        gap = gaps.pop(0)
        for i in range(len(gaps)-1, max(-1, len(gaps)-100), -1):
            if gcd(gap, gaps[i]) == 1:
                gaps.pop(i)
                blocks += 1
                break
    constant_cap = max(len(values) for values in residue.values())
    return blocks, max(len(xs)-blocks, constant_cap)


def replay(path, rows, tag, checked):
    baseline, _, best_distinct, _, _, digest = CASES[tag]
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest
    xs = json.loads(data)["marks"]
    forms = []
    for row in rows:
        x, z, y, w = (xs[i] for i in row)
        gap = x - z
        assert gap > 0 and w - y == 2*gap
        forms.append((gap, gap + 2*(y-z), (2*z+gap)*y-2*z*z))
    cutoff = checked["cutoff"]
    target = checked["competing_graph_score_upper"] + 1
    large = large_gap_primes(forms, cutoff, baseline)
    # With zero or one spoiled row the earlier group bound suffices.
    hard_primes = sorted(p for p, count in large.items() if count >= 2)
    small_primes = primes_through(cutoff)
    quartet_primes = []
    column_primes = []
    worst = 0
    for p in small_primes + hard_primes:
        assert p != baseline
        free, largest_root = root_counts(forms, p, p <= cutoff)
        bound = cutoff + free + largest_root
        if bound > target:
            # Any score beyond cutoff+free fixes t in the prime field. The
            # verified row gcd and single-residue bounds give G in it too.
            bound = min(bound, max(cutoff+free, exponent_column_bound(xs, p)))
            if bound <= target:
                column_primes.append(p)
            else:
                blocks, quartet_bound = coprime_quartets(xs, p)
                bound = min(bound, quartet_bound)
                quartet_primes.append([p, blocks])
        assert bound <= target, (tag, p, bound, target)
        worst = max(worst, bound)
    assert checked["largest_possible_single_residue_class"] < cutoff
    assert (baseline-1)//2 + len(xs)-best_distinct < target
    generator, inverse = {"H10": (3, 843251), "H15": (5, 814585861)}[tag]
    rotation = CASES[tag][1]
    best_raw = sum(pow(generator, inverse*(x+rotation) % (baseline-1), baseline)
                   == inverse*(x+rotation) % baseline for x in xs)
    assert best_raw == best_distinct + 1 and target > cutoff+1
    return {"baseline_raw_score": best_raw, "raw_competitor_upper": target,
            "replacement_radius": (best_raw-target-1)//2,
            "small_primes_checked": len(small_primes),
            "large_primes_dividing_any_row_difference": len(large),
            "max_spoiled_rows_at_a_large_prime": max(large.values(), default=0),
            "exceptional_large_primes_checked": len(hard_primes),
            "largest_refined_prime_bound": worst,
            "primes_using_exponent_columns": column_primes,
            "prime_and_disjoint_coprime_quartets": quartet_primes}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("H10", "H15", "certificate"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    cert = json.loads(args.certificate.read_text())
    result = {}
    for tag in CASES:
        path = getattr(args, tag)
        checked = verify(path, cert[tag], tag)
        result[tag] = replay(path, cert[tag], tag, checked)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
