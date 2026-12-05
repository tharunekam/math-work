"""Optimize simultaneous residue coverage when each row contains at most two sites."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


def matching(sites, primes):
    sites = tuple(sorted(sites))
    vertices = set(sites)
    assert len(sites) == len(vertices) and len(primes) == len(set(primes))
    assert all(p > 0 for p in primes)
    rows = []
    for p in primes:
        buckets = defaultdict(list)
        for n in sites:
            buckets[n % p].append(n)
        if any(len(group) > 2 for group in buckets.values()):
            raise ValueError("A residue can cover at least three sites")
        rows.append([tuple(group) for group in buckets.values() if len(group) == 2])

    @cache
    def choose(index, used):
        if index == len(primes):
            return ()
        best = choose(index + 1, used)
        for a, b in rows[index]:
            if a in used or b in used:
                continue
            tail = choose(index + 1, used | {a, b})
            proposal = ((primes[index], a, b),) + tail
            if len(proposal) > len(best):
                best = proposal
        return best

    pairs = choose(0, frozenset())
    endpoints = {n for _, a, b in pairs for n in (a, b)}
    used_primes = {p for p, _, _ in pairs}
    unused = [p for p in primes if p not in used_primes]
    unmatched = sorted(vertices - endpoints)
    assignment = {p: a % p for p, a, _ in pairs}
    assignment.update({p: n % p for p, n in zip(unused, unmatched)})
    assignment.update({p: 0 for p in unused if p not in assignment})
    covered = sorted(n for n in sites if any(n % p == r for p, r in assignment.items()))
    maximum = min(len(sites), len(primes) + len(pairs))
    assert len(covered) == maximum
    return {
        "sites": sites,
        "primes": primes,
        "pairs": pairs,
        "maximum_covered": maximum,
        "sum_of_single_prime_capacities": sum(2 if opts else bool(sites) for opts in rows),
        "maximizing_assignment": assignment,
        "covered": covered,
        "complete": maximum == len(sites),
    }


def direct_maximum(sites, primes):
    return max(
        sum(any(n % p == r for p, r in zip(primes, assignment)) for n in sites)
        for assignment in product(*(range(p) for p in primes))
    )


def main():
    root = Path(__file__).resolve().parent
    result = json.loads((root.parent / "exact61/search-result.json").read_bytes())
    primes = result["primes"]
    residues = result["lower"]["residues"]
    cut = primes.index(37)
    large_profiles = {}
    for length in (131, 132):
        sites = [
            n for n in range(1, length + 1)
            if all(n % p != r for p, r in zip(primes[:cut], residues[:cut]))
        ]
        large_profiles[length] = matching(sites, primes[cut:])
    assert large_profiles[131]["complete"] and not large_profiles[132]["complete"]
    tested = 0
    for family in ([], [3, 5], [5, 7], [3, 5, 7]):
        points = tuple(range(0, 4 * min(family), 2)) if family else (0,)
        for k in range(len(points) + 1):
            for sites in combinations(points, k):
                exact = matching(sites, family)
                assert exact["maximum_covered"] == direct_maximum(sites, family)
                tested += 1
    collision = matching([0, 2, 10, 14], [5, 7])
    assert collision["maximum_covered"] == 3
    assert collision["sum_of_single_prime_capacities"] == 4
    print(json.dumps({
        "exhaustive_small_profiles": tested,
        "cutoff_61": large_profiles,
        "separate_capacities_overcount": collision,
    }, indent=2))


if __name__ == "__main__":
    main()
