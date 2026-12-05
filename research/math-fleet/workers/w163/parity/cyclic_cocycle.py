"""Search translation-invariant triple signs for large tetrahedron-parity support."""

import argparse
import itertools
import json
import math
import random
from collections import Counter


def rotations(vertices, n):
    return {tuple(sorted((x - origin) % n for x in vertices)) for origin in vertices}


def orbit_reps(n, k):
    for tail in itertools.combinations(range(1, n), k - 1):
        subset = (0, *tail)
        rooted_orbit = rotations(subset, n)
        if min(rooted_orbit) == subset:
            yield subset, len(rooted_orbit) * n // k


def parity_basis(rows):
    pivots = {}
    for row in rows:
        while row:
            top = row.bit_length() - 1
            if top not in pivots:
                pivots[top] = row
                break
            row ^= pivots[top]
    return tuple(pivots.values())


def prepare(n, k):
    triples = [t for t, _ in orbit_reps(n, 3)]
    indices = {key: index for index, key in enumerate(triples)}
    triple_masks = {t: 1 << indices[min(rotations(t, n))]
                    for t in itertools.combinations(range(n), 3)}
    four_masks = {}
    for four in itertools.combinations(range(n), 4):
        mask = 0
        for t in itertools.combinations(four, 3):
            mask ^= triple_masks[t]
        four_masks[four] = mask
    records = []
    for subset, weight in orbit_reps(n, k):
        # The remaining 4-face parities follow by summing faces of each 5-set.
        anchor, *tail = subset
        rows = (four_masks[(anchor, *face)] for face in itertools.combinations(tail, 3))
        records.append((parity_basis(rows), weight))
    assert sum(weight for _, weight in records) == math.comb(n, k)
    return triples, records


def compatible(records, signs):
    return sum(weight for rows, weight in records
               if all((signs & row).bit_count() % 2 == 0 for row in rows))


def direct_audit(n, k, base_triples):
    """Enumerate all subsets and all 4-faces directly, without row reduction."""
    signed = {tuple(sorted((x + d) % n for x in t))
              for t in base_triples for d in range(n)}
    odd = {face for face in itertools.combinations(range(n), 4)
           if sum(t in signed for t in itertools.combinations(face, 3)) % 2}
    clean = sum(all(face not in odd for face in itertools.combinations(vertices, 4))
                for vertices in itertools.combinations(range(n), k))
    return clean, len(odd)


def search(n, k, seed, tries):
    if not 4 <= k <= n:
        raise ValueError("require 4 <= k <= n")
    triples, records = prepare(n, k)
    rand = random.Random(seed)
    best = math.comb(n, k) + 1
    histogram = Counter()
    for trial in range(1, tries + 1):
        trial_word = rand.getrandbits(len(triples))
        count = compatible(records, trial_word)
        histogram[count] += 1
        if count < best:
            best = count
            best_word = trial_word
            if best == 0:
                break
    witness = [t for i, t in enumerate(triples) if best_word & (1 << i)]
    independent_count, odd_count = direct_audit(n, k, witness)
    assert independent_count == best
    independent_checks = math.comb(k - 1, 3)
    ranks = Counter()
    for rows, weight in records:
        ranks[len(rows)] += weight
    # One random bit per cyclic orbit of triples. Translate dependence can lower rank.
    from fractions import Fraction
    exact_mean = sum(Fraction(weight, 1 << r) for r, weight in ranks.items())
    return {"n": n, "k": k, "seed": seed, "attempt_limit": tries,
            "candidates_scored": trial, "triple_orbits": len(triples),
            "k_set_orbits": len(records), "unrestricted_parity_rank": independent_checks,
            "rank_histogram_counting_all_k_sets": dict(sorted(ranks.items())),
            "uniform_cyclic_signs_mean_compatible": str(exact_mean),
            "best_compatible_k_sets": best, "direct_verified_compatible_k_sets": independent_count,
            "odd_tetrahedra": odd_count, "one_representative_per_negative_triple_orbit": witness}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("--seed", type=int, default=161)
    parser.add_argument("--tries", type=int, default=250)
    args = parser.parse_args()
    print(json.dumps(search(args.n, args.k, args.seed, args.tries), indent=2))
