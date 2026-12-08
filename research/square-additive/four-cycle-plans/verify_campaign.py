"""Independent standard-library check of coverage and exact integer cost bounds."""
import argparse
import hashlib
import json
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from math import gcd, prod
from pathlib import Path


def matching(order):
    a, b, c, d = order
    return frozenset((frozenset((a, d)), frozenset((b, c))))


def classification():
    base_edges = list(combinations(range(5), 2))
    pairs = [(a,b) for a,b in combinations(base_edges, 2) if not (set(a) & set(b))]
    classes = {}
    counts = {}
    for size in range(1, 9):
        full = set()
        dependent = 0
        eligible_counts = Counter()
        for other in combinations(range(1, 16), size - 1):
            # One bit per prime block in the sign word for each of the five roots.
            # A column reversal has already translated the first pattern to zero.
            support = (0, *other)
            words = [0] + [sum(((m >> col) & 1) << pos for pos, m in enumerate(support))
                           for col in range(4)]
            diffs = {e: words[e[0]] ^ words[e[1]] for e in base_edges}
            if len(set(words)) < 5 or len(set(diffs.values())) < 10:
                dependent += 1
                continue
            admitted = 0
            for i, (a,b) in enumerate(pairs):
                have = {((diffs[a] >> j) & 1, (diffs[b] >> j) & 1) for j in range(size)}
                if len(have) < 4:
                    admitted |= 1 << i
            assert admitted
            full.add(admitted)
            eligible_counts[admitted.bit_count()] += 1
        counts[str(size)] = dict(dependent=dependent, full_rank=sum(eligible_counts.values()),
                                 admissible_splits_by_count=[list(x) for x in sorted(eligible_counts.items())])
        classes[size] = full
    return pairs, classes, counts


def schedules(eligible):
    valid = [not any(not (s & e) for e in eligible) for s in range(32768)]
    return [[i for i in range(15) if s >> i & 1] for s in range(32768) if valid[s]
            and all(not valid[s - (1 << i)] for i in range(15) if s >> i & 1)]


@cache
def factor(value):
    f = Counter()
    p = 2
    while p * p <= value:
        while not value % p:
            f[p] += 1
            value //= p
        p += 1 if p == 2 else 2
    if value > 1:
        f[value] = 1
    return f


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--plan', type=Path, required=True)
    cli.add_argument('--seeds', type=Path, required=True)
    args = cli.parse_args()
    p = json.loads(args.plan.read_bytes())
    seeds = json.loads(args.seeds.read_bytes())
    assert p['seeds_sha256'] == hashlib.sha256(args.seeds.read_bytes()).hexdigest()
    assert len(p['tables']) == len(seeds) == 71
    orders = p['orderings']
    assert len(orders) == len({matching(order) for order in orders}) == 45
    pairs, classes, counts = classification()
    assert counts == p['classification']
    local_schedules = {k: schedules(classes[k]) for k in (5, 6, 7)}
    assert [len(local_schedules[k]) for k in (5, 6, 7)] == [140, 936, 207]
    global_by_edges = {matching(order): j for j, order in enumerate(orders)}
    local_global = []
    for omit in range(6):
        cols = [i for i in range(6) if i != omit]
        local_global.append([global_by_edges[frozenset(frozenset(cols[i] for i in e) for e in pair)]
                             for pair in pairs])
    # The published masks use the solver's local ordering, restricted to five labels.
    published_order = [tuple(x) for x in orders if max(x) <= 4]
    assert len(published_order) == 15
    pub_to_ours = [{frozenset(frozenset(edge) for edge in pair): i for i, pair in enumerate(pairs)}
                   [matching(order)] for order in published_order]
    totals = {k:Counter() for k in ('5', '6', '7')}
    for i, (s, t) in enumerate(zip(seeds, p['tables'], strict=True), 1):
        assert t['table'] == i
        roots = s[1]
        def gap(a, b):
            return factor(abs(roots[a] - roots[b])) + factor(roots[a] + roots[b])
        weights = []
        for r, (a, b, c, d) in enumerate(orders):
            fg = gap(a,b) + gap(c,d) + gap(a,c) + gap(d,b)
            weight = prod(e+1 for e in fg.values())
            vals = [n*n for n in (roots[a], roots[b], roots[c], roots[d])]
            va, vb, vc, vd = vals
            bits = max(abs((va-vb)*(vc-vd)), abs((va-vc)*(vd-vb))).bit_length()
            assert list(t['cost_and_max_product_bits'][r]) == [weight, bits]
            weights.append(weight)
        for ks, plan in t['plans'].items():
            k = int(ks)
            chosen = set(plan['indices'])
            assert plan['indices'] == sorted(chosen, key=lambda j:(weights[j], j))
            actual = sum(weights[j] for j in chosen)
            assert actual == plan['unsigned_ratios']
            denom = p['share_denominator']
            shares = plan['first_node_cost_share_numerators']
            assert len(shares) == 45 and all(0 <= v <= denom * weights[j] for j, v in enumerate(shares))
            visits = Counter()
            lower_numer, native_omit = 0, []
            for omit, table_map in enumerate(local_global):
                mask = sum(1 << h for h, j in enumerate(table_map) if j in chosen)
                for s_size in range(1, k + 1):
                    assert all(mask & e for e in classes[s_size])
                assert plan['masks_by_omitted_column'][omit] == sum(
                    1 << j for j, ours in enumerate(pub_to_ours) if mask >> ours & 1)
                native_mask = sum(1 << h for h,j in enumerate(table_map)
                                  if t['cost_and_max_product_bits'][j][1] <= 61)
                if all(native_mask & e for s_size in range(1, k+1) for e in classes[s_size]):
                    native_omit.append(omit)
                prices = []
                for j in table_map:
                    prices.append(shares[j] if visits[j] == 0 else denom*weights[j]-shares[j])
                    visits[j] += 1
                lower_numer += min(sum(prices[h] for h in config) for config in local_schedules[k])
            assert native_omit == plan['native_feasible_omitted_columns']
            if i == 6 and k == 5:
                # Table 2 already has a complete registered run of all its orderings.
                # Check the minimum directly for the next two engine-accessible five-sets.
                safe = [j for j, (_, bits) in enumerate(t['cost_and_max_product_bits']) if bits <= 61]
                assert safe == [0, 1, 2, 4] and native_omit == [4, 5]
                viable = []
                for size in range(len(safe) + 1):
                    for pick in combinations(safe, size):
                        masks = [sum(1 << h for h,j in enumerate(local_global[o]) if j in pick)
                                 for o in native_omit]
                        if all(mask & option for mask in masks for option in classes[5]):
                            viable.append((sum(weights[j] for j in pick), pick))
                assert min(viable) == (12300288, (0, 1, 2))

            assert set(visits.values()) == {2} and len(visits) == 45
            unit = reduce(gcd, weights)
            lower = -(-lower_numer // (denom * unit)) * unit
            assert lower == plan['lower_bound'] <= actual
            assert plan['fit_61bit_indices'] == [j for j in plan['indices']
                                                if t['cost_and_max_product_bits'][j][1] <= 61]
            totals[ks].update(selected=len(chosen), unsigned_ratios=actual, certified_lower_bound=lower,
                              proved_optimal_tables=int(actual==lower),
                              fit_61bit_ratios=sum(weights[j] for j in plan['fit_61bit_indices']))
    for ks, v in totals.items():
        assert all(p['summary'][ks][key] == val for key, val in v.items())
        asc = sorted(p['tables'], key=lambda t:(t['plans'][ks]['unsigned_ratios'], t['table']))
        assert p['summary'][ks]['tables_ascending_cost'] == [t['table'] for t in asc]
    print(f'All 71 tables, 426 five-column sets and {3*426} coverage plans pass. '
          f'Exactly {sum(x["proved_optimal_tables"] for x in totals.values())}/213 costs match their certified lower bound.')


if __name__ == '__main__':
    main()
