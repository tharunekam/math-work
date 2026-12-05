"""Exhaust the small cyclic cores and check an explicit non-prime-power family member."""

from itertools import combinations
import json


def differences(core, v):
    return {(a - b) % v for a in core for b in core if a != b}


def sidon(core, v):
    return len(differences(core, v)) == len(core) * (len(core) - 1)


def list_candidates(core, v, s):
    present = differences(core, v)
    outsiders = set(range(v)) - set(core)
    return {x for x in outsiders if sum((x - a) % v in present for a in core) <= 4 * s}


def check_core(core, v):
    k = len(core)
    present = differences(core, v)
    delta = v - 1 - len(present)
    outsiders = set(range(v)) - set(core)
    for x in outsiders:
        actual = sum((b + c - a - x) % v == 0 for a in core for b in core for c in core)
        assert actual == sum((x - a) % v in present for a in core)
    for s in range(min(1, k) + 1):
        d = k - 4 * s
        candidates = list_candidates(core, v, s)
        if d > 0 and d * d > delta:
            assert len(candidates) * (d * d - delta) <= delta * (d - 1)
        for x in outsiders - candidates:
            for retained in combinations(core, k - s):
                assert not sidon((*retained, x), v)


def check_perfect_completions(v, k):
    perfect = [frozenset(d) for d in combinations(range(v), k) if sidon(d, v)]
    counts = [0, 0]
    for core in combinations(range(v), k - 1):
        if not sidon(core, v):
            continue
        a = frozenset(core)
        actual = [p for p in perfect if a <= p]
        proposed = a | list_candidates(core, v, 0)
        accepted = len(proposed) == k and sidon(proposed, v)
        assert len(actual) == int(accepted)
        if accepted:
            assert proposed == actual[0]
        counts[int(accepted)] += 1
    return dict(modulus=v, cardinality=k, perfect_sets=len(perfect),
                rejected_cores=counts[0], accepted_cores=counts[1])


def main():
    checked = 0
    for v in range(3, 17):
        for k in range(2, 6):
            if k * (k - 1) > v - 1:
                continue
            for a in combinations(range(v), k):
                if sidon(a, v):
                    check_core(a, v)
                    checked += 1
    small_completion = check_perfect_completions(21, 5)
    parent = {39, 59, 78, 83, 89, 91, 118, 125, 156, 166, 178, 181, 182, 199, 227, 236, 250}
    v = 273
    assert differences(parent, v) == set(range(1, v))
    erasures = 0
    for removed in combinations(sorted(parent), 2):
        a = parent - set(removed)
        assert list_candidates(a, v, 0) == set(removed)
        erasures += 1
    print(json.dumps(dict(small_cores=checked, moduli=[3, 16], small_completion=small_completion,
                          non_prime_power_core_card=15, verified_parent_card=len(parent),
                          verified_modulus=v, two_erasure_tests=erasures), indent=2))


if __name__ == "__main__":
    main()
