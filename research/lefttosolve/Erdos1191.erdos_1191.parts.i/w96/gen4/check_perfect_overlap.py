"""Exhaustively check all eligible single-step repairs in reproducible finite examples."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from random import Random


def positive_gaps(points):
    return {b - a for a, b in combinations(sorted(points), 2)}


def sidon(points):
    return len(positive_gaps(points)) == len(points) * (len(points) - 1) // 2


def pair_tables(points):
    ordered = sorted(points)
    gaps = {b - a: b for a, b in combinations(ordered, 2)}
    sums = {a + b: b for a, b in combinations_with_replacement(ordered, 2)}
    return gaps, sums


def audit(old, tail, additions, gap, protected, stats):
    smallest = min(additions)
    enlarged = old | additions
    tail_gaps, tail_sums = pair_tables(tail)
    old_gaps, old_sums = pair_tables(old)
    new_gaps, new_sums = pair_tables(enlarged)
    hit_gaps = (new_gaps.keys() - old_gaps.keys()) & tail_gaps.keys()
    hit_sums = (new_sums.keys() - old_sums.keys()) & tail_sums.keys()
    removed = {tail_gaps[d] for d in hit_gaps} | {tail_sums[s] for s in hit_sums}
    assert all(2 * y >= smallest for y in removed)
    assert protected not in removed
    assert len(removed) <= 4 * len(old) + 6
    final = enlarged | (tail - removed)
    assert sidon(final)
    assert gap in positive_gaps(final)
    stats['one_new' if protected is not None else 'two_new'] += 1
    stats['with_deletion'] += bool(removed)
    stats['gap_hits'] += len(hit_gaps)
    stats['sum_hits'] += len(hit_sums)
    stats['double_hits'] += sum(2 * tail_sums[s] == s for s in hit_sums)


def sample(seed, stats):
    rng = Random(seed)
    p = (37, 53, 73)[seed % 3]
    a = 1 + rng.randrange(p - 1)

    def residue(n):
        return a * n % p

    def in_j(n):
        v = residue(n)
        return 8 * v < p or 8 * v > 7 * p

    def in_i(n):
        return 3 * p < 8 * residue(n) < 5 * p

    old = set()
    for n in range(13):
        if in_j(n) and rng.randrange(3) and sidon(old | {n}):
            old.add(n)
    candidates = [n for n in range(24, 451) if in_i(n)]
    rng.shuffle(candidates)
    tail = set()
    for n in candidates:
        if sidon(old | tail | {n}):
            tail.add(n)
    represented = positive_gaps(old | tail)
    for g in range(1, 34):
        if g in represented:
            continue
        threshold = 4 * (max(old, default=0) + g + 1)
        if 4 * min(residue(g), p - residue(g)) < p:
            for m in range(threshold + 1, 600):
                if in_j(m) and in_j(m + g):
                    audit(old, tail, {m, m + g}, g, None, stats)
        else:
            for t in tail:
                m = t + g
                if m > threshold and in_j(m):
                    audit(old, tail, {m}, g, t, stats)


if __name__ == '__main__':
    stats = Counter()
    for seed in range(60):
        sample(seed, stats)
    assert all(stats[k] > 0 for k in ['one_new', 'two_new', 'gap_hits', 'sum_hits', 'double_hits'])
    for label in sorted(stats):
        print(f'{label} = {stats[label]}')
