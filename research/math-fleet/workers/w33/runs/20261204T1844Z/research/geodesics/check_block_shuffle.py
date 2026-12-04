#!/usr/bin/env python3
"""Exact finite checks of the bounded-block alternating-shuffle proof."""
import hashlib
import itertools
import json
import math
import random
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path


def blocks_from_sizes(sizes):
    result = []
    offset = 0
    for size in sizes:
        result.append(tuple(range(offset, offset + size)))
        offset += size
    return tuple(result)


def allocation(permutation, window_size):
    answer = [0] * len(permutation)
    for position, coordinate in enumerate(permutation):
        answer[coordinate] = position // window_size
    return tuple(answer)


def ambiguity(blocks, placement):
    result = 0
    for block in blocks:
        counts = Counter(placement[i] for i in block)
        result += sum(count for count in counts.values() if count >= 2)
    return result


def rational_moment_bound(sizes, window_size):
    remaining = sum(sizes)
    result = Fraction(1)
    for size in sizes:
        if size >= 2:
            assert remaining >= 2
            K = (2 ** size - 1) * math.comb(size, 2)
            result *= 1 + Fraction(K * (window_size - 1), remaining - 1)
        remaining -= size
    assert remaining == 0
    return result


def coordinate_moment_bound(sizes, window_size, stop_remaining=0):
    remaining = sum(sizes)
    assert 0 <= stop_remaining < remaining
    result = Fraction(4 ** stop_remaining)
    for size in sizes:
        for earlier_blockmates in range(size):
            if remaining == stop_remaining:
                return result
            assert remaining >= 1
            result *= 1 + Fraction(3 * earlier_blockmates * (window_size - 1), remaining)
            remaining -= 1
    assert remaining == 0 == stop_remaining
    return result


def window_data(sizes, permutations, window_size):
    n = sum(sizes)
    blocks = blocks_from_sizes(sizes)
    groups = defaultdict(list)
    for index, permutation in enumerate(permutations):
        groups[allocation(permutation, window_size)].append(index)
    lengths = [min(window_size, n - start) for start in range(0, n, window_size)]
    denominator = math.prod(math.comb(length, length // 2) for length in lengths)
    group_size = math.prod(math.factorial(length) for length in lengths)
    total_moment = 0
    for placement, indices in groups.items():
        assert len(indices) == group_size
        total_moment += len(indices) * 2 ** ambiguity(blocks, placement)
    exact_moment = Fraction(total_moment, math.factorial(n))
    upper_moment = rational_moment_bound(sizes, window_size)
    assert exact_moment <= upper_moment
    for stop_remaining in range(n):
        assert exact_moment <= coordinate_moment_bound(sizes, window_size, stop_remaining)
    return groups, denominator, exact_moment, upper_moment


def rule_keys(sizes):
    keys = []
    block_for = {}
    for block in blocks_from_sizes(sizes):
        mask = sum(1 << i for i in block)
        for i in block:
            block_for[i] = mask
            remaining = [j for j in block if j != i]
            for bits in range(1 << len(remaining)):
                prefix = sum(1 << j for k, j in enumerate(remaining) if (bits >> k) & 1)
                keys.append((i, prefix))
    return tuple(keys), block_for


def successes(permutations, signs, block_for):
    answer = []
    edge_checks = 0
    for permutation in permutations:
        prefix = 0
        successful = True
        for position, i in enumerate(permutation):
            local = prefix & block_for[i]
            intrinsic_positive = signs[i, local]
            desired_positive = position % 2 == 0
            # tau=(-1)^local_rank*a, sigma=(-1)^outside_rank*tau.
            tau_positive = intrinsic_positive ^ (local.bit_count() % 2 == 1)
            sigma_positive = tau_positive ^ ((prefix ^ local).bit_count() % 2 == 1)
            assert sigma_positive == (intrinsic_positive == desired_positive)
            edge_checks += 1
            successful = successful and sigma_positive
            prefix |= 1 << i
        answer.append(successful)
    return answer, edge_checks


def test_rules(sizes, full_exhaustion=False, samples=32):
    n = sum(sizes)
    permutations = tuple(itertools.permutations(range(n)))
    blocks = blocks_from_sizes(sizes)
    keys, block_for = rule_keys(sizes)
    if full_exhaustion:
        rule_bits = range(1 << len(keys))
    else:
        rng = random.Random(20261204 + sum((i + 1) * x for i, x in enumerate(sizes)))
        rule_bits = [0, (1 << len(keys)) - 1]
        rule_bits += [rng.getrandbits(len(keys)) for _ in range(samples - 2)]
    windows = {L: window_data(sizes, permutations, L) for L in range(1, n + 1)}
    rule_count = conditional_checks = edge_checks = 0
    max_paths = 0
    for bits in rule_bits:
        signs = {key: bool((bits >> j) & 1) for j, key in enumerate(keys)}
        success, count = successes(permutations, signs, block_for)
        edge_checks += count
        rule_count += 1
        max_paths = max(max_paths, sum(success))
        for L, (groups, denominator, exact_moment, upper_moment) in windows.items():
            assert Fraction(sum(success), math.factorial(n)) <= exact_moment / denominator
            assert Fraction(sum(success), math.factorial(n)) <= upper_moment / denominator
            for placement, indices in groups.items():
                surviving = sum(success[index] for index in indices)
                assert surviving * denominator <= (2 ** ambiguity(blocks, placement)) * len(indices)
                conditional_checks += 1
    return dict(block_sizes=sizes, rules_checked=rule_count,
                exhaustive_rules=full_exhaustion, max_paths_observed=max_paths,
                conditional_window_checks=conditional_checks,
                edge_correspondence_checks=edge_checks)


def moment_only():
    sizes_to_check = [(1,) * n for n in range(1, 7)]
    sizes_to_check += [(2, 1), (1, 2), (2, 2), (2, 2, 1), (1, 2, 2),
                       (2, 2, 2), (3, 1), (3, 2), (2, 3), (3, 3),
                       (4, 2), (2, 4), (2, 2, 2, 2), (3, 3, 2)]
    checks = coordinate_checks = 0
    for sizes in sizes_to_check:
        n = sum(sizes)
        permutations = tuple(itertools.permutations(range(n)))
        for L in range(1, n + 1):
            window_data(sizes, permutations, L)
            checks += 1
            coordinate_checks += n
    return dict(partitions_checked=len(sizes_to_check), window_moment_checks=checks,
                coordinate_and_truncated_moment_checks=coordinate_checks)


def main():
    result = dict(moment_only=moment_only(), rule_checks=[
        test_rules((2, 2), full_exhaustion=True),
        test_rules((2, 2, 2)),
        test_rules((3, 3)),
        test_rules((4, 2)),
    ])
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":"))
    receipt = dict(status="PASS", command="python3 w33-research/geodesics/check_block_shuffle.py",
                   result=result, result_sha256=hashlib.sha256(canonical.encode()).hexdigest())
    destination = Path(__file__).with_name("block-shuffle-checks.json")
    destination.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
