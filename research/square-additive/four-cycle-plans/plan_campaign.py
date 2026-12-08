"""Select low-cost signed four-cycle tests on every five-label subset of a six-column grid."""
import argparse
import hashlib
import json
from collections import Counter
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path


def column_bit(pattern, i):
    return 0 if i == 0 else pattern >> (i - 1) & 1


def orderings(n):
    result = []
    for a, b, c, d in combinations(range(n), 4):
        result += [(a, b, c, d), (a, b, d, c), (a, c, d, b)]
    return result


def split(order):
    a, b, c, d = order
    return tuple(sorted((tuple(sorted((a, d))), tuple(sorted((b, c))))))


def obstruction_options():
    quadrants = []
    for order in orderings(5):
        edges = split(order)
        masks = [0] * 4
        for pattern in range(16):
            bits = [column_bit(pattern, i) ^ column_bit(pattern, j) for i, j in edges]
            masks[2 * bits[0] + bits[1]] |= 1 << pattern
        quadrants.append(masks)
    all_full = {}
    counts = {}
    for k in range(1, 9):
        full = set()
        dependent = 0
        by_count = Counter()
        for others in combinations(range(1, 16), k - 1):
            patterns = (0, *others)
            relations = [v for v in range(1, 16)
                         if all((v & s).bit_count() % 2 == 0 for s in patterns)]
            if relations:
                # Append the anchor when the relative-coordinate relation has odd size.
                # These are exactly equality of two roots or equality of two root pairs.
                assert all(v.bit_count() + v.bit_count() % 2 in (2, 4) for v in relations)
                dependent += 1
                continue
            support = sum(1 << s for s in patterns)
            options = sum(1 << i for i, quadrants_i in enumerate(quadrants)
                          if any(not support & quadrant for quadrant in quadrants_i))
            assert options
            full.add(options)
            by_count[options.bit_count()] += 1
        all_full[k] = sorted(full)
        counts[k] = {'dependent': dependent, 'full_rank': sum(by_count.values()),
                     'admissible_splits_by_count': sorted(by_count.items())}
    return all_full, counts


def local_maps():
    index = {split(order): i for i, order in enumerate(orderings(6))}
    maps = []
    for omitted in range(6):
        kept = [i for i in range(6) if i != omitted]
        maps.append([index[split(tuple(kept[i] for i in order))] for order in orderings(5)])
    return maps


def set_cover(full, k, maps):
    essentials = []
    for options in sorted(full[k], key=int.bit_count):
        if all(options & smaller != smaller for smaller in essentials):
            essentials.append(options)
    constraints = []
    for local in maps:
        for options in essentials:
            constraints.append([local[i] for i in range(15) if options >> i & 1])
    covers = [0] * 45
    for i, options in enumerate(constraints):
        for j in options:
            covers[j] |= 1 << i
    return covers, (1 << len(constraints)) - 1


@cache
def factor(n):
    factors = Counter()
    assert n > 0
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] += 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] += 1
    return factors


def table_sizes(roots):
    facts = {(i, j): factor(roots[j] - roots[i]) + factor(roots[i] + roots[j])
             for i, j in combinations(range(6), 2)}
    cols = [r * r for r in roots]

    def gap(i, j):
        return facts[min(i, j), max(i, j)]

    result = []
    for a, b, c, d in orderings(6):
        L = (cols[a] - cols[b]) * (cols[c] - cols[d])
        H = (cols[a] - cols[c]) * (cols[d] - cols[b])
        left, right = gap(a, b) + gap(c, d), gap(a, c) + gap(b, d)
        assert prod(p ** e for p, e in left.items()) == abs(L)
        assert prod(p ** e for p, e in right.items()) == abs(H)
        cost = prod(1 + left[p] + right[p] for p in left.keys() | right.keys())
        result.append((cost, max(abs(L), abs(H)).bit_length()))
    return result


def choose(covers, target, costs):
    def augment(seed, power):
        chosen = set(seed)
        remaining = target
        for j in chosen:
            remaining &= ~covers[j]
        scale = [w ** power for w in costs]
        while remaining:
            j = max(range(45), key=lambda j: ((covers[j] & remaining).bit_count() / scale[j], -costs[j], -j))
            assert covers[j] & remaining
            chosen.add(j)
            remaining &= ~covers[j]
        for j in sorted(chosen, key=lambda j: (-costs[j], j)):
            others = 0
            for i in chosen - {j}:
                others |= covers[i]
            if others == target:
                chosen.remove(j)
        return chosen

    def score(indices):
        return sum(costs[i] for i in indices), sorted(indices)

    choices = [augment([], power) for power in (0.35, 0.6, 0.85, 1, 1.3, 1.7)]
    chosen = min(choices, key=score)
    # Refill after dropping a pair. This exploits quartets shared by two five-sets.
    for _ in range(2):
        alternatives = [chosen]
        for i, j in combinations(sorted(chosen), 2):
            alternatives.append(augment(chosen - {i, j}, 1))
        improved = min(alternatives, key=score)
        if score(improved) >= score(chosen):
            break
        chosen = improved
    return sorted(chosen, key=lambda j: (costs[j], j))


def validate_selection(chosen, maps, full, k):
    certificates = []
    for local in maps:
        picked = sum(1 << i for i, global_i in enumerate(local) if global_i in chosen)
        missed = [m for size in range(1, k + 1) for m in full[size] if not picked & m]
        assert not missed
        certificates.append(picked)
    return certificates


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--seeds', type=Path, required=True)
    cli.add_argument('--output', type=Path, required=True)
    args = cli.parse_args()
    data = json.loads(args.seeds.read_text())
    full, counts = obstruction_options()
    maps = local_maps()
    covers = {k: set_cover(full, k, maps) for k in (5, 6, 7)}
    results = []
    for i, (_, roots, _) in enumerate(data, 1):
        sizes = table_sizes(roots)
        costs = [c for c, _ in sizes]
        plans = {}
        for k in (5, 6, 7):
            chosen = choose(*covers[k], costs)
            cert = validate_selection(set(chosen), maps, full, k)
            plans[k] = dict(indices=chosen, unsigned_ratios=sum(costs[j] for j in chosen),
                            fit_61bit_indices=[j for j in chosen if sizes[j][1] <= 61],
                            masks_by_omitted_column=cert)
        results.append(dict(table=i, cost_and_max_product_bits=sizes, plans=plans))
    data = dict(seeds_sha256=hashlib.sha256(args.seeds.read_bytes()).hexdigest(),
                orderings=orderings(6), classification=counts,
                summary={k:dict(selected=sum(len(t['plans'][k]['indices']) for t in results),
                                unsigned_ratios=sum(t['plans'][k]['unsigned_ratios'] for t in results),
                                fit_61bit_ratios=sum(t['cost_and_max_product_bits'][j][0] for t in results
                                                     for j in t['plans'][k]['fit_61bit_indices']))
                         for k in (5, 6, 7)},
                full_45_ratios=sum(sum(c for c, _ in t['cost_and_max_product_bits']) for t in results),
                tables=results)
    args.output.write_text(json.dumps(data, separators=(',', ':')) + '\n')
    print(json.dumps(data['summary']), 'all 45 per table:', data['full_45_ratios'])


if __name__ == '__main__':
    main()
