#!/usr/bin/env python3
"""Exact finite checks for sparse intrinsic-sign dependency windows."""
import hashlib
import itertools
import json
import math
import random
from collections import Counter
from fractions import Fraction
from pathlib import Path


def rank_check():
    counts = []
    for n in range(1, 7):
        choices = [[None] + [j for j in range(n) if j != i] for i in range(n)]
        count = 0
        for witnesses in itertools.product(*choices):
            parent = list(range(n))
            def root(i):
                while parent[i] != i:
                    i = parent[i]
                return i
            rank = selected = 0
            for i, j in enumerate(witnesses):
                if j is None:
                    continue
                selected += 1
                u, v = root(i), root(j)
                if u != v:
                    parent[u] = v
                    rank += 1
            assert 2 * rank >= selected
            count += 1
        assert count == n ** n
        counts.append(dict(n=n, witness_maps=count))
    return counts


def ambiguity(dependencies, colors):
    return sum(any(colors[i] == colors[j] for j in neighbors)
               for i, neighbors in enumerate(dependencies))


def moment_checks():
    rng = random.Random(20261204)
    cases = []
    for n in range(1, 7):
        families = [tuple(() for _ in range(n)),
                    tuple(tuple(j for j in range(n) if j != i) for i in range(n))]
        families += [tuple(tuple(j for j in range(n) if j != i and rng.randrange(3) == 0)
                           for i in range(n)) for _ in range(3)]
        for family in families:
            q, square_root = 4, 2
            total = sum(2 ** ambiguity(family, colors)
                        for colors in itertools.product(range(q), repeat=n))
            exact = Fraction(total, q ** n)
            bound = math.prod(1 + Fraction(len(neighbors), square_root) for neighbors in family)
            assert exact <= bound
            cases.append((n, sum(map(len, family))))
    return dict(dependency_families=len(cases), color_assignments=sum(4 ** n for n, _ in cases))


def conditional_counts():
    n = 4
    families = [((1,), (2,), (3,), (0,)),
                ((1, 2, 3), (0,), (0,), (0,)),
                tuple(tuple(j for j in range(n) if j != i) for i in range(n))]
    permutations = tuple(itertools.permutations(range(n)))
    rng = random.Random(86)
    rule_count = conditionals = 0
    for family in families:
        keys = []
        masks = []
        for i, neighbors in enumerate(family):
            masks.append(sum(1 << j for j in neighbors))
            for bits in range(1 << len(neighbors)):
                keys.append((i, sum(1 << j for k, j in enumerate(neighbors) if (bits >> k) & 1)))
        for _ in range(16):
            signs = {key: bool(rng.randrange(2)) for key in keys}
            rule_count += 1
            survival = []
            for permutation in permutations:
                seen = 0
                valid = True
                for position, i in enumerate(permutation):
                    valid = valid and (signs[i, seen & masks[i]] == (position % 2 == 0))
                    seen |= 1 << i
                survival.append(valid)
            for q in (2, 3):
                for colors in itertools.product(range(q), repeat=n):
                    compatible = [k for k, permutation in enumerate(permutations)
                                  if all(colors[permutation[j]] <= colors[permutation[j+1]]
                                         for j in range(n-1))]
                    lengths = Counter(colors)
                    denominator = math.prod(math.comb(lengths[j], lengths[j] // 2) for j in range(q))
                    group_size = math.prod(math.factorial(lengths[j]) for j in range(q))
                    assert len(compatible) == group_size
                    lhs = sum(survival[k] for k in compatible) * denominator
                    rhs = (2 ** ambiguity(family, colors)) * group_size
                    assert lhs <= rhs
                    conditionals += 1
    return dict(rule_samples=rule_count, conditional_window_counts=conditionals)


def main():
    result = dict(witness_rank=rank_check(), moments=moment_checks(), conditional=conditional_counts())
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":"))
    receipt = dict(status="PASS", command="python3 w33-research/geodesics/check_sparse_shuffle.py",
                   result=result, result_sha256=hashlib.sha256(canonical.encode()).hexdigest())
    Path(__file__).with_name("sparse-shuffle-checks.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
