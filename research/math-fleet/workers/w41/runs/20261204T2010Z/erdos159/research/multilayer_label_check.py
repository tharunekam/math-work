"""Independent finite checks of multilayer label reserves and the occupancy inequality."""

from collections import Counter
from itertools import combinations
from random import Random
import json

from c4_only_pentagon_check import c4_free, opposite, polarity
from pentagon_depth_check import edges_of, expand, graph, independence_function, indices, union_neighbors


def occupancy(nbr, totals):
    full = (1 << len(nbr)) - 1
    independent = [s for s in range(full + 1) if not union_neighbors(nbr, s) & s]
    count = len(independent)
    weighted_size = sum(s.bit_count() for s in independent)
    degree_bound = max(1, max((row.bit_count() for row in nbr), default=0))
    for threshold in range(1, 6):
        scale = 2**threshold + 1
        assert 12 * degree_bound * weighted_size * scale >= (
            len(nbr) * count * min(6 * degree_bound, threshold * scale))
    for v in indices(full):
        center = 1 << v
        groups = {}
        for chosen in independent:
            outside = chosen & ~(nbr[v] | center)
            stats = groups.setdefault(outside, [0, 0, 0])
            stats[0] += 1
            stats[1] += int(bool(center & chosen))
            stats[2] += (nbr[v] & chosen).bit_count()
        for outside, (extensions, center_count, leaf_total) in groups.items():
            available = nbr[v] & ~union_neighbors(nbr, outside)
            t = available.bit_count()
            matches = sum(1 for _ in edges_of(nbr, available))
            assert extensions == 1 + 3**matches * 2**(t - 2 * matches)
            assert center_count == 1
            assert 6 * leaf_total >= t * extensions
            totals["conditioning_patterns"] += 1
    totals["occupancy_graphs"] += 1


def independent_samples(nbr, deep):
    if deep.bit_count() <= 8:
        sample = deep
        while sample:
            if not union_neighbors(nbr, sample) & sample:
                yield sample
            sample = (sample - 1) & deep
    else:
        random = Random(deep)
        order = list(indices(deep))
        for _ in range(6):
            random.shuffle(order)
            selected = 0
            for x in order:
                if not nbr[x] & selected:
                    selected |= 1 << x
            yield selected
    yield 0


def chain(nbr, edge_sequence, alpha, totals, restrictions=None):
    full = (1 << len(nbr)) - 1
    current = full
    sides = []
    all_sides = 0
    reserve = 0
    raw_count = 0
    no_triangle = not any(nbr[x] & nbr[y] for x, y in edges_of(nbr, full))
    for j, (u, v) in enumerate(edge_sequence):
        assert (1 << u) & current and (1 << v) & current and nbr[u] >> v & 1
        old_endpoint_rows = 0
        for side in sides:
            for z in (u, v):
                label = nbr[z] & side
                assert label.bit_count() == 1
                old_endpoint_rows |= label
                raw_count += 1
        assert not old_endpoint_rows & reserve
        assert old_endpoint_rows.bit_count() >= 4 * j - 1
        if no_triangle:
            assert old_endpoint_rows.bit_count() == 4 * j
        reserve |= old_endpoint_rows
        left = current & nbr[u] & ~(nbr[v] | (1 << v))
        right = current & nbr[v] & ~(nbr[u] | (1 << u))
        local = old_endpoint_rows | left | right
        for x in indices(local):
            assert (nbr[x] & local).bit_count() <= (0 if no_triangle else 1)
        if no_triangle:
            assert 4 * j + (nbr[u] & current).bit_count() + (nbr[v] & current).bit_count() <= alpha + 2
        assert not left & right and not (left | right) & all_sides
        sides.extend([left, right])
        all_sides |= left | right
        current = opposite(nbr, current, u, v)
        if restrictions is not None and restrictions[j] is not None:
            current &= restrictions[j]
    k = len(edge_sequence)
    d = 2 * k - 1
    assert reserve.bit_count() >= d * (k - 1)
    assert not reserve & current and not union_neighbors(nbr, reserve) & current
    assert max(((nbr[x] & all_sides).bit_count() for x in indices(all_sides)), default=0) <= d
    totals["lost_duplicates_within_deeper_endpoint_pairs"] += raw_count - reserve.bit_count()
    for deep in independent_samples(nbr, current):
        touched = union_neighbors(nbr, deep)
        free = all_sides & ~touched
        assert not reserve & ~free
        assert free.bit_count() == sum((s & ~touched).bit_count() for s in sides)
        s = deep.bit_count()
        assert (alpha - s) * 12 * d >= free.bit_count() * ((d.bit_length() - 1) // 2)
        for threshold in range(1, 6):
            scale = 2**threshold + 1
            assert 12 * d * (alpha - s) * scale >= free.bit_count() * min(6*d, threshold*scale)
        if no_triangle:
            for j in range(k):
                width = ((sides[2*j] | sides[2*j+1]) & ~touched).bit_count()
                assert alpha - s >= 4*j + width
        totals["deep_independent_samples"] += 1
    totals["chains"] += 1
    totals["longest_chain"] = max(totals["longest_chain"], k)


def main():
    totals = Counter()
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            nbr = graph(n, (pairs[i] for i in indices(mask)))
            if c4_free(nbr):
                occupancy(nbr, totals)
    for prime in (2, 3, 5):
        nbr = polarity(prime)
        full = (1 << len(nbr)) - 1
        a = independence_function(nbr)(full)
        for x, y in edges_of(nbr, full):
            child = opposite(nbr, full, x, y)
            for u, v in edges_of(nbr, child):
                grandchild = opposite(nbr, child, u, v)
                if grandchild:
                    chain(nbr, [(x, y), (u, v)], a, totals)
                    if child.bit_count() > 5:
                        for removable in indices(child & ~((1 << u) | (1 << v) | grandchild)):
                            chain(nbr, [(x, y), (u, v)], a, totals, [child ^ (1 << removable), None])
                            break
    # An outer triangle label shared by the adjacent endpoints of a deeper pentagon.
    base = graph(5, [(x, (x + 1) % 5) for x in range(5)])
    merged = expand(base)
    merged[6] ^= 1 << 1
    merged[1] ^= 1 << 6
    merged[5] |= 1 << 1
    merged[1] |= 1 << 5
    assert c4_free(merged)
    before = totals["lost_duplicates_within_deeper_endpoint_pairs"]
    chain(merged, [(15, 16), (0, 1)], independence_function(merged)((1 << 17)-1), totals)
    assert totals["lost_duplicates_within_deeper_endpoint_pairs"] == before + 1
    for starting in [graph(1, []), graph(3, [(0, 1), (1, 2), (0, 2)])]:
        nbr = starting
        chosen_edges = []
        for _ in range(6):
            old_n = len(nbr)
            nbr = expand(nbr)
            chosen_edges.insert(0, (3*old_n, 3*old_n + 1))
            for k in range(1, len(chosen_edges) + 1):
                chain(nbr, chosen_edges[:k], 2 * old_n, totals)
    print(json.dumps(totals, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
