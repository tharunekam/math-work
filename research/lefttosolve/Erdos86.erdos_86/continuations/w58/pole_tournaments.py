"""Exact checks for the pole tournaments and acyclic USO bounds."""

from itertools import combinations, product
from math import comb
import json


def vertices(n):
    return range(1 << n)


def parity(x):
    return x.bit_count() % 2


def orientation_from_mask(n, mask):
    """Return an orientation. A mask bit selects the outgoing lower endpoint."""
    out = [0] * (1 << n)
    edge = 0
    for i in range(n):
        bit = 1 << i
        for x in vertices(n):
            if x & bit:
                continue
            tail = x if (mask >> edge) & 1 else x | bit
            out[tail] |= bit
            edge += 1
    return out


def is_uso(out):
    return all((x ^ y) & (out[x] ^ out[y])
               for x in range(len(out)) for y in range(x))


def face_vertices(base, free):
    subset = free
    while True:
        yield (base & ~free) | subset
        if subset == 0:
            break
        subset = (subset - 1) & free


def is_acyclic(out, base, free):
    face = list(face_vertices(base, free))
    indegree = {x: (free & ~out[x]).bit_count() for x in face}
    stack = [x for x in face if not indegree[x]]
    seen = 0
    while stack:
        x = stack.pop()
        seen += 1
        edges = out[x] & free
        while edges:
            bit = edges & -edges
            edges -= bit
            y = x ^ bit
            indegree[y] -= 1
            if indegree[y] == 0:
                stack.append(y)
    return seen == len(face)


def score_values(weights):
    return [sum(a if y & (1 << i) else -a for i, a in enumerate(weights))
            for y in vertices(len(weights))]


def deficit(out, scores):
    return sum(abs(val) for val in scores) - sum(
        (-1 if parity(x) else 1) * scores[out[x]] for x in range(len(out)))


def unit_face_bounds(n, unit_deficit):
    checks = 0
    for c in range(n + 1):
        if n - 2*c - 2 > 0:
            assert unit_deficit >= 4 * (1 << c) * (n - 2*c - 2)
            checks += 1
    return checks


def rank_bounds(n, out, unit_deficit=None):
    """Check the neighbor order, then both global moment inequalities."""
    full = (1 << n) - 1
    for reversed_phase, signs in enumerate((out, [full ^ v for v in out])):
        incoming = [n - v.bit_count() for v in signs]
        stack = [v for v in vertices(n) if incoming[v] == 0]
        order = {}
        while stack:
            x = stack.pop()
            order[x] = len(order)
            for i in range(n):
                if signs[x] & (1 << i):
                    y = x ^ (1 << i)
                    incoming[y] -= 1
                    if incoming[y] == 0:
                        stack.append(y)
        assert len(order) == len(out)
        for x in vertices(n):
            if unit_deficit is None and parity(x) != reversed_phase:
                continue
            neighbors = sorted((x ^ (1 << i) for i in range(n)
                                if signs[x] & (1 << i)), key=order.__getitem__)
            for r, y in enumerate(neighbors):
                for later in neighbors[r+1:]:
                    assert signs[y] & (later ^ x)
                assert signs[y].bit_count() >= len(neighbors) - r - 1
    bad = []
    good = []
    for x, bits in enumerate(out):
        z = 2 * bits.bit_count() - n
        (bad if (-1 if parity(x) else 1)*z < 0 else good).append(abs(z))
    if unit_deficit is not None:
        assert unit_deficit == 2*sum(bad)
    assert sum(z*(z-2) for z in good) <= 2*sum((n-z)*z for z in bad)
    assert 2*(n-1)*sum(bad) >= sum(z*(z-2) for z in good + bad)
    return (2 if unit_deficit is not None else 1)*len(out)


def check_poles(n, out):
    full = (1 << n) - 1
    counts = []
    for signs in [out, [full ^ v for v in out]]:
        pole = signs.index(full)
        rows = [signs[pole ^ (1 << i)] for i in range(n)]
        assert all(v.bit_count() == (n - 1)//2 for v in rows)
        for i, j in combinations(range(n), 2):
            assert (((rows[i] >> j) ^ (rows[j] >> i)) & 1) == 1
        cyclic = 0
        for triple in combinations(range(n), 3):
            face = sum(1 << i for i in triple)
            is_triangle = all((rows[i] & face).bit_count() == 1 for i in triple)
            assert is_triangle == (not is_acyclic(signs, pole, face))
            cyclic += is_triangle
        assert cyclic == n * (n*n-1)//24
        counts.append(cyclic)
    return counts


def dominant(n, axis):
    full = (1 << n) - 1
    mark = 1 << axis
    return [(x & (full ^ mark)) | (mark if not parity(x) else 0)
            for x in vertices(n)]


def brackets(n):
    """Outgoing bits obtained by inverting the cyclic parenthesis branch map."""
    out = [-1] * (1 << n)
    for y in vertices(n):
        mapped = y
        for i in range(n):
            balance = 0
            for step in range(1, n):
                balance += 1 if y & (1 << ((i + step) % n)) else -1
                if balance <= 0:
                    if balance == 0:
                        mapped ^= 1 << i
                    break
        assert out[mapped ^ 1] == -1
        out[mapped ^ 1] = y
    return out


def local_links(n, out, acyclic):
    full = (1 << n) - 1
    retained = [full ^ signs if parity(x) else signs for x, signs in enumerate(out)]
    for x, mask in enumerate(retained):
        for i, j in combinations((i for i in range(n) if mask & (1 << i)), 2):
            z = x ^ (1 << i) ^ (1 << j)
            if retained[z] & (1 << i) and retained[z] & (1 << j):
                return False
    for x, mask in enumerate(retained):
        axes = [i for i in range(n) if mask & (1 << i)]
        incoming = {i: set() for i in axes}
        for i, j in combinations(axes, 2):
            z = x ^ (1 << i) ^ (1 << j)
            if retained[z] & (1 << j):
                incoming[i].add(j)
            if retained[z] & (1 << i):
                incoming[j].add(i)
            assert not (j in incoming[i] and i in incoming[j])
        for i in axes:
            assert len(incoming[i]) >= len(axes) + retained[x ^ (1 << i)].bit_count() - n - 1
        if acyclic and axes:
            assert any(not incoming[i] for i in axes)
            assert min(len(axes) + retained[x ^ (1 << i)].bit_count() for i in axes) <= n+1
    return True


def census(n):
    full = (1 << n) - 1
    edge_count = n * (1 << (n-1))
    prices = [(w, score_values(w)) for w in product(range(3), repeat=n)]
    best = {w: None for w, _ in prices}
    counts = dict(orientations=1 << edge_count, uso=0, acyclic_uso=0,
                  weighted_bounds=0, unit_facet_bounds=0, extremal_poles=0,
                  ordered_vertex_neighborhoods=0, square_free=0,
                  acyclic_square_free=0, square_free_root_links=0,
                  acyclic_square_free_rank_neighborhoods=0)
    units = score_values([1] * n)
    for mask in range(1 << edge_count):
        out = orientation_from_mask(n, mask)
        acyclic = is_acyclic(out, 0, full)
        if local_links(n, out, acyclic):
            counts["square_free"] += 1
            counts["square_free_root_links"] += len(out)
            if acyclic:
                counts["acyclic_square_free"] += 1
                counts["acyclic_square_free_rank_neighborhoods"] += rank_bounds(n, out)
        if not is_uso(out):
            continue
        counts["uso"] += 1
        delta = deficit(out, units)
        assert delta >= 0 and delta % 4 == 0
        if n >= 3 and n % 2 and delta == 0:
            check_poles(n, out)
            counts["extremal_poles"] += 2
        if not acyclic:
            continue
        counts["acyclic_uso"] += 1
        counts["ordered_vertex_neighborhoods"] += rank_bounds(n, out, delta)
        counts["unit_facet_bounds"] += unit_face_bounds(n, delta)
        for w, scores in prices:
            gap = deficit(out, scores)
            assert gap >= 4 * max(0, sum(w) - 2*max(w))
            best[w] = gap if best[w] is None else min(gap, best[w])
            counts["weighted_bounds"] += 1
    for w, _ in prices:
        assert (best[w] == 0) == (sum(w) <= 2*max(w))
    counts["weight_vectors"] = len(prices)
    return counts


def main():
    small = {n: census(n) for n in range(1, 4)}
    poles = {}
    for n in range(3, 12, 2):
        out = brackets(n)
        assert is_uso(out)
        assert deficit(out, score_values([1] * n)) == 0
        poles[n] = dict(cyclic_source_and_sink=check_poles(n, out),
                        incident_triples_at_each_pole=comb(n, 3))
    dominant_checks = facet_checks = neighborhoods = 0
    for n in range(1, 9):
        for i in range(n):
            out = dominant(n, i)
            assert is_uso(out) and is_acyclic(out, 0, (1 << n)-1)
            for offset in (0, 1):
                weights = [j % 4 for j in range(n)]
                weights[i] = sum(weights) - weights[i] + offset
                assert deficit(out, score_values(weights)) == 0
                dominant_checks += 1
            facet_checks += unit_face_bounds(n, deficit(out, score_values([1] * n)))
            neighborhoods += rank_bounds(n, out, deficit(out, score_values([1] * n)))
    print(json.dumps(dict(exhaustive=small, odd_uniform_extrema=poles,
                          dominant_axis_checks=dominant_checks,
                          dominant_axis_facet_bounds=facet_checks,
                          dominant_axis_ordered_neighborhoods=neighborhoods), indent=2))


if __name__ == "__main__":
    main()
