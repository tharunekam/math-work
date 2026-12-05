"""Check the optimal number of full-prime residue branches by integer arithmetic.

A feasible fractional cover of the holes prevents a strict nonnegative
weighted terminal certificate. Counts certified here are lower bounds
for every adaptive tree, including trees that never appear in the upper witness.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73)
POINTS = range(1, 96)
ROOT = Path(__file__).resolve().parent
COVERED = set()
STATS = Counter()


def check_cover(row):
    fixed = tuple(sorted(tuple(item) for item in row["fixed"]))
    assert len(set(p for p, _ in fixed)) == len(fixed)
    assert all(p in PRIMES and isinstance(r, int) and 0 <= r < p for p, r in fixed)
    free = set(PRIMES) - dict(fixed).keys()
    den = int(row["den"])
    assert den > 0
    budgets = defaultdict(int)
    mass = {}
    for p, r, n0 in row["weights"]:
        n = int(n0)
        assert p in free and 0 <= r < p and (p, r) not in mass and n > 0
        mass[p, r] = n
        budgets[p] += n
    assert all(b <= den for b in budgets.values())
    for point in POINTS:
        if any(point % p == r for p, r in fixed):
            continue
        assert sum(mass.get((p, point % p), 0) for p in free) >= den
        STATS["hole_inequalities"] += 1
    STATS["positive_masses"] += len(mass)
    STATS["fractional_witnesses"] += 1
    return fixed


def add_subsets(fixed):
    # A newly unfixed prime can put all its budget on its former class.
    for length in range(len(fixed) + 1):
        COVERED.update(combinations(fixed, length))


def append_class(fixed, p, r):
    assert p not in dict(fixed)
    return tuple(sorted((*fixed, (p, r))))


@lru_cache(None)
def free_primes(fixed):
    return tuple(p for p in PRIMES if p not in dict(fixed))


@lru_cache(None)
def fractional(fixed):
    if fixed in COVERED:
        return True
    return sum((Fraction(1, p) for p in free_primes(fixed)), Fraction(0)) >= 1


@lru_cache(None)
def arity_lower(fixed):
    # Failure to exhibit a cover gives only the unconditional one-leaf bound.
    return min(free_primes(fixed)) if fractional(fixed) else 1


SPECIAL = {
    ((3, 1), (5, 2)): 17, ((3, 2), (5, 4)): 17,
    ((3, 1), (7, 2)): 15, ((3, 2), (7, 3)): 15,
    ((5, 2), (7, 2)): 13, ((5, 4), (7, 3)): 13,
}


def check_every_query(fixed, target, child_bound):
    if target <= 1:
        return
    assert fractional(fixed), (fixed, target, "uncertified nonterminal")
    for p in free_primes(fixed):
        if p >= target:
            continue
        total = sum(child_bound(append_class(fixed, p, r)) for r in range(p))
        assert total >= target, (fixed, p, total, target)
        STATS["nontrivial_query_inequalities"] += 1


def pair_lower(fixed):
    return SPECIAL.get(fixed, arity_lower(fixed))


def singleton_targets(p):
    if p == 3:
        return (35, 45, 45)
    if p == 5:
        return (21, 21, 31, 21, 31)
    if p == 7:
        return (15, 15, 25, 25, 15, 15, 15)
    return tuple(125 // p + (r < 125 % p) for r in range(p))


def check_upper(rows):
    leaves = {}
    for residues, weights in rows:
        key = tuple(residues)
        assert key not in leaves and len(key) in (3, 4)
        fixed = tuple(zip(PRIMES, key))
        assert all(0 <= r < p for p, r in fixed)
        holes = [i for i in POINTS if all(i % p != r for p, r in fixed)]
        assert len(holes) == len(weights)
        assert all(type(w) is int and w >= 0 for w in weights)
        cap = 0
        for p in free_primes(fixed):
            buckets = [0] * p
            for i, w in zip(holes, weights):
                buckets[i % p] += w
            cap += max(buckets)
        assert sum(weights) > cap
        leaves[key] = sum(weights) - cap
    for complete in product(*(range(p) for p in PRIMES[:4])):
        assert (complete[:3] in leaves) != (complete in leaves)
    assert len(leaves) == 125
    return len(leaves)


def main():
    keys = set()
    for path in sorted(ROOT.glob("covers-*.json")):
        for row in json.loads(path.read_bytes()):
            fixed = check_cover(row)
            reflected = tuple((p, (96-r) % p) for p, r in fixed)
            unique = min(fixed, reflected)
            assert unique not in keys
            keys.add(unique)
            add_subsets(fixed)
            add_subsets(reflected)
    assert len(keys) == 307
    for fixed, target in SPECIAL.items():
        check_every_query(fixed, target, arity_lower)
    assert fractional(())
    for p in PRIMES:
        thresholds = singleton_targets(p)
        assert len(thresholds) == p and sum(thresholds) == 125
        for r, target in enumerate(thresholds):
            check_every_query(((p, r),), target, pair_lower)
        STATS["first_primes"] += 1
    upper = check_upper(json.loads((ROOT.parents[1] / "weighted-73.json").read_bytes()))
    print(json.dumps(dict(STATS, global_lower=125, attained_upper=upper), sort_keys=True))


if __name__ == "__main__":
    main()
