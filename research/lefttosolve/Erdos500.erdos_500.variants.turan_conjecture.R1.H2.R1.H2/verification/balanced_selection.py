"""Exact checks for balanced representative repair, exploiting symmetries of the example graphs."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json


def example(name, sizes, special_blocks, tripartite, eta):
    starts = []
    color = []
    block = []
    for i, size in enumerate(sizes):
        starts.append(len(color))
        color.extend([i % 3] * size)
        block.extend([i] * size)
    n = len(color)
    k = len(sizes)
    incoming = Counter()
    special = []
    for i in special_blocks:
        special.append(starts[i] + incoming[i])
        incoming[i] += 1
        assert incoming[i] <= sizes[i]
    edge = tuple(sorted(special))
    assert len(set(edge)) == 3 and k >= 4

    def base(e):
        return tripartite and len({color[x] for x in e}) == 3

    def host(e):
        return base(e) ^ (tuple(sorted(e)) == edge)

    # Color classes account for all unaffected four-sets, independently of class sizes.
    attainable = set()
    for colors in product(range(3), repeat=4):
        attainable.add(sum(tripartite and len({colors[x] for x in t}) == 3
                           for t in combinations(range(4), 3)))
    assert attainable <= {0, 2}
    bad = 0
    for x in range(n):
        if x in edge:
            continue
        quartet = edge + (x,)
        f = sum(host(e) for e in combinations(quartet, 3))
        assert f < 4
        bad += f == 1
    assert bad == n - 3

    # All other coordinates cancel. Enumerate every affected representative coordinate value.
    active = tuple(sorted(incoming))
    rows = Counter()
    total_active = prod(sizes[i] for i in active)
    full_reps = prod(sizes)
    all_distinct = len(active) == 3
    population = prod(sizes[i] for i in active) if all_distinct else 0
    raw_error = 6 * int(all_distinct)
    rep_for = {}
    for chosen in product(*(range(starts[i], starts[i] + sizes[i]) for i in active)):
        picked = dict(zip(active, chosen))
        hit = all(picked[block[v]] == v for v in edge)
        # All edges agree with the clean coarse table except the three special coordinates.
        sample_clean = not hit
        edits = population - 1 if hit else 1
        sampled_table_error = 6 * population if hit else 0
        rows[(sample_clean, edits, sampled_table_error)] += 1
        if sample_clean and not rep_for:
            rep_for = picked
    assert total_active == sum(rows.values())
    assert all(Fraction(mult * full_reps, total_active).denominator == 1 for mult in rows.values())
    clean = sum(mult for (good, _, _), mult in rows.items() if good)
    mean_cost = Fraction(sum(mult * edits for (_, edits, _), mult in rows.items()), total_active)
    mean_sampled = Fraction(sum(mult * val for (_, _, val), mult in rows.items()), total_active)
    assert mean_sampled == raw_error
    full_good = Fraction(clean, total_active) * full_reps
    assert full_good.denominator == 1
    assert Fraction(total_active-clean, total_active) <= Fraction(bad, min(sizes)**4)
    assert 4 * bad < min(sizes)**4
    budget = 2 * raw_error + 3 * n**2 * max(sizes)
    assert budget < eta * n**3 / 4
    assert 6 * mean_cost <= budget
    cut = eta * n**3 / 12
    assert mean_cost < Fraction(clean, total_active) * cut
    assert rep_for and any(good and edits < cut and edits <= eta * comb(n, 3)
                           for good, edits, _ in rows)
    return dict(n=n, labels=k, min_fiber=min(sizes), max_fiber=max(sizes), eta=str(eta),
                changed_edge='deletion' if base(edge) else 'addition', one_edge_quartets=bad,
                true_germs_checked=total_active, full_representatives=str(full_reps),
                failure_probability=str(Fraction(total_active-clean, total_active)),
                mean_edits=str(mean_cost), raw_table_error=raw_error, mean_sample_error=str(mean_sampled),
                ordered_budget=budget, total_good_draws=str(full_good.numerator),
                chosen_edit_distance=min(edits for good, edits, _ in rows if good))


if __name__ == '__main__':
    scenarios = [
        ('balanced_clean_base_minus_edge', [16]*96, (0,1,2), True, Fraction(1,3)),
        ('unequal_clean_base_minus_edge', [13+(i%5) for i in range(90)], (0,1,2), True, Fraction(1,3)),
        ('empty_plus_cross_class_edge', [13+(i%5) for i in range(90)], (0,1,2), False, Fraction(1,3)),
        ('empty_plus_repeated_class_edge', [13+(i%5) for i in range(90)], (0,0,1), False, Fraction(1,3)),
        ('empty_plus_one_class_edge', [13+(i%5) for i in range(90)], (0,0,0), False, Fraction(1,3)),
    ]
    result = {name:example(name, sizes, special, base, eta)
              for name,sizes,special,base,eta in scenarios}
    data = (json.dumps(result,sort_keys=True,indent=2) + '\n').encode()
    Path(__file__).with_suffix('.json').write_bytes(data)
    print(sha256(data).hexdigest(), [(k,x['n'],x['failure_probability'],x['mean_edits']) for k,x in result.items()])
