"""Search balanced Gaussian masks using two separated split primes and audit ideal powers."""
from collections import Counter
from itertools import combinations
from math import prod
import json


def norm_difference(z, w):
    return (z[0] - w[0]) ** 2 + (z[1] - w[1]) ** 2


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def ideal_class(z, g):
    x, y = z
    a, b = g
    q = a * a + b * b
    return ((a * x + b * y) % q, (a * y - b * x) % q)


def multiply(g, h):
    a, b = g
    c, d = h
    return (a * c - b * d, a * d + b * c)


def check_ideal_power_bound(a, b, primes):
    n = len(a)
    internal = [norm_difference(x, y) for side in (a, b) for x, y in combinations(side, 2)]
    cross = [norm_difference(x, y) for x in a for y in b]
    internal_product = prod(internal)
    bound = 1
    rows = []
    for g0 in primes:
        g = g0
        prime_norm = g0[0] ** 2 + g0[1] ** 2
        j = 0
        while g[0] ** 2 + g[1] ** 2 <= max(internal + cross):
            j += 1
            q = prime_norm ** j
            aa = Counter(ideal_class(z, g) for z in a)
            bb = Counter(ideal_class(z, g) for z in b)
            collision = sum(count * bb[label] for label, count in aa.items())
            quotient, remainder = divmod(n, q)
            minimum = q * quotient ** 2 + remainder * (2 * quotient + 1)
            lower = max(minimum - n, collision - n)
            pairs = sum(v * (v - 1) // 2 for bins in (aa, bb) for v in bins.values())
            assert 0 <= lower <= pairs
            bound *= prime_norm ** lower
            if lower:
                rows.append([list(g0), j, q, lower, pairs])
            g = multiply(g, g0)
    assert internal_product % bound == 0
    return {"internal_product_bits": internal_product.bit_length(),
            "divisor_bound_bits": bound.bit_length(), "nonzero_terms": rows}


def search(side, low, high):
    points = [(x, y) for x in range(side) for y in range(side)]
    edges = []
    for x in points:
        edges.append(sum(1 << j for j, y in enumerate(points)
                         if x != y and (norm_difference(x, y) % low == 0
                                       or norm_difference(x, y) % high == 0)))
    full = (1 << len(points)) - 1
    best = None
    checked = 0
    def consider(a_idx, pool):
        nonlocal best, checked
        n = min(len(a_idx), pool.bit_count())
        if n < 2 or (best is not None and n < best[0]):
            return
        aa = [points[i] for i in a_idx[:n]]
        b_options = list(bit_indices(pool))
        for reverse in (False, True):
            bb = [points[i] for i in (b_options[::-1] if reverse else b_options)[:n]]
            norms = {norm_difference(x, y) for x in aa for y in bb}
            assert all(d and (d % low == 0 or d % high == 0) for d in norms)
            checked += 1
            if not all(any(d % p != 0 for d in norms) for p in (low, high)):
                continue
            score = (n, -len(norms))
            if best is None or score > best[:2]:
                best = (*score, aa, bb, sorted(norms))
    origin = points.index((side // 2, side // 2))
    for seed in range(len(points)):
        if seed == origin:
            continue
        active = [origin, seed]
        pool = edges[origin] & edges[seed]
        remaining = full ^ ((1 << origin) | (1 << seed))
        consider(active, pool)
        while pool.bit_count() >= len(active) + 1:
            candidates = list(bit_indices(remaining))
            if not candidates:
                break
            nxt = max(candidates, key=lambda k: ((edges[k] & pool).bit_count(), -k))
            narrowed = pool & edges[nxt]
            if narrowed.bit_count() < len(active) + 1:
                break
            active.append(nxt)
            remaining &= ~(1 << nxt)
            pool = narrowed
            consider(active, pool)
    if best is None:
        return {"side": side, "primes": [low, high], "witness": None,
                "trimmed_masks_tested": checked}
    n, neg_count, a, b, norms = best
    assert len(set(a)) == len(set(b)) == n and set(a).isdisjoint(b)
    ideals = [(1,1), (3,0), (2,1), (2,-1), (7,0), (3,2), (3,-2),
              (4,1), (4,-1), (5,2), (5,-2), (7,2), (7,-2), (9,4), (9,-4)]
    return {"side": side, "primes": [low, high], "color_size": n,
            "distance_count": -neg_count, "A": a, "B": b, "norms": norms,
            "trimmed_masks_tested": checked, "ideal_power_audit": check_ideal_power_bound(a,b,ideals)}


if __name__ == "__main__":
    print(json.dumps([search(side, p, q) for side, p, q in
                      [(12,5,53), (16,5,97), (16,13,97), (22,5,97)]], indent=2))
