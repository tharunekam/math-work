"""Exhaustive labelled Q3 test of the late-facet independence estimate."""

from collections import Counter
from functools import cache
from itertools import combinations, product
import json


@cache
def edges(n):
    return [(i, x) for i in range(n) for x in range(1 << n) if not x & (1 << i)]


@cache
def axes_mask(n, axes):
    return sum(1 << slot for slot, (i, _) in enumerate(edges(n)) if axes & (1 << i))


@cache
def translate(n, graph, vector):
    positions = edges(n)
    new = 0
    for slot, (i, x) in enumerate(positions):
        if graph & (1 << slot):
            moved = (i, (x ^ vector) & ~(1 << i))
            new |= 1 << positions.index(moved)
    return new


@cache
def vertex_subsets(n):
    rows = []
    for subset in range(1 << (1 << n)):
        internal = sum(1 << slot for slot, (i, x) in enumerate(edges(n))
                       if subset & (1 << x) and subset & (1 << (x ^ (1 << i))))
        rows.append((subset.bit_count(), internal))
    return sorted(rows, reverse=True)


@cache
def independence(n, graph):
    return next(size for size, internal in vertex_subsets(n) if not graph & internal)


@cache
def split(n, graph):
    lower = upper = 0
    for s, (i, x) in enumerate(edges(n-1)):
        low = edges(n).index((i, x))
        high = edges(n).index((i, x | (1 << (n-1))))
        if graph & (1 << low):
            lower |= 1 << s
        if graph & (1 << high):
            upper |= 1 << s
    return lower, upper


def face_masks(n):
    for i, j in combinations(range(n), 2):
        for x in range(1 << n):
            if not x & ((1 << i) | (1 << j)):
                yield sum(1 << edges(n).index(e) for e in (
                    (i, x), (i, x ^ (1 << j)), (j, x), (j, x ^ (1 << i))))


def check_terminal(graph, totals):
    n = 3
    lower, upper = {n: graph}, {}
    for k in range(n-1, 0, -1):
        lower[k], upper[k] = split(k+1, lower[k+1])
    for a in range(1, n):
        for translations in product(*(range(1 << k) for k in range(a, n))):
            projections = {a: list(range(1 << a))}
            classes = {}
            for k, t in enumerate(translations, start=a):
                old = projections[k]
                classes[k] = old[t]
                projections[k+1] = old + [x ^ old[t] for x in old]
            for axes in range(1 << a):
                anchor = lower[a] & axes_mask(a, axes)
                direct_loss = 0
                for slot, (d, x) in enumerate(edges(n)):
                    if not axes & (1 << d) or graph & (1 << slot):
                        continue
                    lower_endpoint = projections[n][x] & ~(1 << d)
                    anchor_slot = edges(a).index((d, lower_endpoint))
                    direct_loss += bool(anchor & (1 << anchor_slot))
                correction = 0
                extra = 0
                for k, t in enumerate(translations, start=a):
                    ideal = translate(k, lower[k], t)
                    restricted = axes_mask(k, axes)
                    loss = (ideal & ~upper[k] & restricted).bit_count()
                    extra += (upper[k] & ~ideal & restricted).bit_count()
                    correction += (2 << (n-k)) * loss
                assert 4 * direct_loss <= correction
                for j in range(a, n):
                    u = classes[j]
                    anchor_alpha = independence(a, anchor & translate(a, anchor, u))
                    axis = 1 << j
                    retained = (graph & axes_mask(n, axis)).bit_count()
                    at_birth = (lower[j+1] & axes_mask(j+1, axis)).bit_count()
                    mature_gain = (retained << j) > (at_birth << (n-1))
                    tested = graph & axes_mask(n, axes | axis)
                    # Equation (1) multiplied by 2^n, with the common half moved over.
                    raw = (anchor_alpha << (n-a)) + (1 << (n-1)) - 2 * retained
                    bound = raw + correction
                    direct_bound = raw + 4 * direct_loss
                    for r, image in enumerate(projections[n]):
                        if image != u:
                            continue
                        obs = independence(n, tested & translate(n, tested, r))
                        assert obs <= bound, (graph, a, translations, axes, j, r, obs, bound)
                        assert obs <= direct_bound, (graph, a, translations, axes, j, r, obs, direct_bound)
                        totals["inequalities"] += 1
                        totals["tight"] += obs == bound
                        totals["direct_bound_tight"] += obs == direct_bound
                        totals["direct_bound_strictly_improves_cumulative_bound"] += direct_bound < bound
                        totals["with_tracked_losses"] += correction > 0
                        totals["with_pure_tracked_additions"] += correction == 0 and extra > 0
                        totals["with_strictly_increased_crossing_density"] += mature_gain
                        totals["late_stage_inequalities"] += n > j+1


def main():
    totals = Counter()
    squares = list(face_masks(3))
    for graph in range(1 << len(edges(3))):
        if any(graph & square == square for square in squares):
            continue
        totals["terminal_square_free_graphs"] += 1
        check_terminal(graph, totals)
    assert totals["terminal_square_free_graphs"] == 2902
    assert all(totals[k] > 0 for k in (
        "with_tracked_losses", "with_pure_tracked_additions",
        "with_strictly_increased_crossing_density", "tight"))
    print(json.dumps(dict(sorted(totals.items())), indent=2))


if __name__ == "__main__":
    main()
