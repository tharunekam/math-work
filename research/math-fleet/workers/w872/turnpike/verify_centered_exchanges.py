"""Check the centered exchange count, signed-site injection and forced collisions."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb


def admissible_sets(n, max_size):
    def extend(labels, sums):
        if len(labels) >= 3:
            yield labels
        if len(labels) == max_size:
            return
        for x in range(labels[-1] + 1 if labels else 1, n + 1):
            added = [u + v + x for u, v in combinations_with_replacement(labels, 2)]
            added.extend(2 * x + u for u in labels)
            added.append(3 * x)
            fresh = set(added)
            if len(fresh) == len(added) and sums.isdisjoint(fresh):
                yield from extend(labels + (x,), sums | fresh)

    yield from extend((), set())


def prefix_bound(m):
    return sum(comb(k // 2, 2) + comb((k + 1) // 2, 2) for k in range(m))


def signed_exchanges(labels, n):
    def radius(x):
        return abs(4 * x - (2 * n + 1))

    sites = {}
    for triple in combinations(labels, 3):
        a, b, c = triple
        recorded = 0
        for negative in triple:
            w = sum(triple) - 2 * negative
            if 1 <= w <= n:
                victim = max(triple, key=radius)
                if radius(w) < radius(victim):
                    assert w not in labels and w not in sites
                    sites[w] = victim
                    recorded += 1
        outer = sorted(triple, key=radius, reverse=True)[:2]
        same_side = (4 * outer[0] < 2 * n + 1) == (4 * outer[1] < 2 * n + 1)
        assert recorded == 1 + same_side
    for a, b in combinations(labels, 2):
        victim = max((a, b), key=radius)
        recorded = 0
        for w in (2 * a - b, 2 * b - a):
            if 1 <= w <= n and radius(w) < radius(victim):
                assert w not in labels and w not in sites
                sites[w] = victim
                recorded += 1
        assert recorded == ((4 * a < 2 * n + 1) == (4 * b < 2 * n + 1))
    assert len(sites) >= comb(len(labels), 3) + prefix_bound(len(labels) + 1)
    return sites


def verify_forced_collisions(labels, sites):
    midpoints = {(u + v) // 2 for u, v in combinations(labels, 2) if (u + v) % 2 == 0}
    centroids = {
        (u + v + t) // 3 for u, v, t in combinations_with_replacement(labels, 3)
        if u != t and (u + v + t) % 3 == 0
    }
    genuine = 0
    for w, victim in sites.items():
        modified = tuple(x for x in labels if x != victim) + (w,)
        fibers = defaultdict(list)
        for triple in combinations_with_replacement(modified, 3):
            fibers[sum(triple)].append(triple)
        collisions = [pair for bucket in fibers.values() for pair in combinations(bucket, 2)]
        assert collisions
        if w in midpoints or w in centroids:
            continue
        for u, v in collisions:
            left, right = Counter(u) - Counter(v), Counter(v) - Counter(u)
            if w in right:
                left, right = right, left
            assert left[w] in (1, 2) and left.total() == right.total() == 3
        genuine += 1
    return genuine


def run(n, max_size):
    counts = Counter()
    minimum = {}
    minimizers = defaultdict(list)
    for labels in admissible_sets(n, max_size):
        m = len(labels)
        signed_exchanges(labels, n)
        counts[m] += 1
        cost = sum(abs(4 * x - (2 * n + 1)) for x in labels)
        if m not in minimum or cost < minimum[m]:
            minimum[m] = cost
            minimizers[m] = []
        if cost == minimum[m]:
            minimizers[m].append(labels)
    sites = genuine = minima = 0
    for group in minimizers.values():
        for labels in group:
            available = signed_exchanges(labels, n)
            sites += len(available)
            genuine += verify_forced_collisions(labels, available)
            minima += 1
    return dict(sorted(counts.items())), minima, sites, genuine


if __name__ == "__main__":
    for n in (18, 25, 36):
        print(n, *run(n, 6))
