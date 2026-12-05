"""Reproduce the complete c=2 square band at k=q-5 for odd primes q >= 17."""
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt

from square_band_graph import verify
from verify_certificates import graph_statistics


def edge(x, y):
    return min(x, y), max(x, y)


def matching(vertices, forbidden):
    """Perfect matching avoiding the specified pairs; first solution suffices."""
    if not vertices:
        return []
    x, *other = vertices
    for y in other:
        if edge(x, y) not in forbidden:
            rest = matching([z for z in other if z != y], forbidden)
            if rest is not None:
                return [(x, y), *rest]
    return None


def cycle(vertices, forbidden):
    """Hamilton cycle in the dense complement for the q-2-column case."""
    def extend(path, todo):
        if not todo:
            return path if edge(path[-1], path[0]) not in forbidden else None
        for x in todo:
            if edge(path[-1], x) not in forbidden:
                out = extend(path + [x], [y for y in todo if y != x])
                if out is not None:
                    return out
        return None

    order = extend(vertices[:1], vertices[1:])
    return {edge(order[i - 1], x) for i, x in enumerate(order)}


def exception_columns(q, t, j):
    squares = {x * x % q for x in range(1, q)}
    nonsquare = next(x for x in range(1, q) if x not in squares)
    if t == q - 4:
        third = next(x for x in range(2, q - 1) if q - 1 not in squares or x not in squares)
        omitted = [1, q - 1, third]
        constants = [a * b % q for a, b in combinations(omitted, 2)
                     if (a in squares) != (b in squares)] + [1]
    elif t == q - 3:
        omitted, constants = [1, q - 1], [1, q - 1]
    else:
        assert t == q - 2
        omitted, constants = [1], [nonsquare]
    cols = [x for x in range(1, q) if x not in omitted]
    switches = []
    for c in constants[:j]:
        pairs = [(x, y) for x, y in combinations(cols, 2) if x * y % q == c]
        assert len(pairs) >= (q - 5) // 2
        switches.append((c, pairs[:(q - 5) // 2]))
    assert len({c for c, _ in switches}) == j
    reserved = {edge(a, b) for _, pairs in switches for a, b in pairs}
    triple = []
    if t % 2:
        triple = list(next(tri for tri in combinations(cols, 3)
                           if all(edge(a, b) not in reserved for a, b in combinations(tri, 2))))
    center_pairs = matching([x for x in cols if x not in triple], reserved)
    assert center_pairs is not None
    required = reserved | set(map(lambda e: edge(*e), center_pairs)) | set(combinations(triple, 2))
    missing_degree = t - 1 - (q - 5)
    if missing_degree == 0:
        deleted = set()
    elif missing_degree == 1:
        deleted = {edge(a, b) for a, b in matching(cols, required)}
    else:
        assert missing_degree == 2
        deleted = cycle(cols, required)
    return cols, switches, center_pairs, triple, set(combinations(cols, 2)) - deleted


def construct(q, n):
    assert q >= 17 and all(q % d for d in range(2, isqrt(q) + 1))
    assert (q - 2) ** 2 <= n < q * q
    return construct_on_columns(q, q - 5, n, exception_columns)


def construct_on_columns(q, k, n, column_supply, pole=False):
    t, r = divmod(n, q)
    assert k + 1 <= t < q and 4 <= k and k % 2 == 0
    if r > t:
        cols, switches, center_pairs, triple, base = column_supply(q, t, r - t - int(pole))
        lone = None
    else:
        cols = list(range(1, t + 1))
        switches = []
        triple = cols[-3:] if r == t and t % 2 else []
        npairs = (r - len(triple)) // 2
        center_pairs = [(cols[2 * i], cols[2 * i + 1]) for i in range(npairs)]
        lone = (cols[r - 1], cols[r]) if r % 2 and r < t else None
        base = {edge(a, b) for i, a in enumerate(cols) for d in range(1, k // 2 + 1)
                for b in [cols[(i + d) % t]]}
    idx = {x: i for i, x in enumerate(cols)}
    point = lambda x, y: idx[x] * q + y % q
    center = lambda x: t * q + idx[x]
    edges = {edge(point(a, y), point(b, a * b - y)) for a, b in base for y in range(q)}

    def to_centers(a, y, b, z):
        u, v = point(a, y), point(b, z)
        edges.remove(edge(u, v))
        edges.update((edge(u, center(a)), edge(v, center(b))))

    for i, (c, pairs) in enumerate(switches):
        y = (-c * pow(2, -1, q)) % q
        new = t * q + t + i
        for a, b in pairs:
            u, v = point(a, -y), point(b, -y)
            edges.remove(edge(u, v))
            edges.update((edge(u, new), edge(v, new)))
    for a, b in center_pairs:
        for y in range(k - int(pole)):
            to_centers(a, y, b, a * b - y)
    if lone:
        a, b = lone
        orbits = [(u, (b*b-u) % q) for u in range(q) if u < (b*b-u) % q]
        for z, w in orbits[:k//2]:
            edges.add(edge(point(b, z), point(b, w)))
            for u in (z, w):
                v = a * b - u
                edges.remove(edge(point(a, v), point(b, u)))
                edges.add(edge(point(a, v), center(a)))
    if triple:
        a, b, c = triple
        pivot = (a*b - b*c + c*a) % q
        orbits = [(y, (pivot-y) % q) for y in range(q) if y < (pivot-y) % q]
        for orbit_index, (y, w) in enumerate(orbits[:k//2]):
            traversal = []
            for v in (y, w):
                traversal.extend(((a, v), (b, a*b-v), (c, b*c-a*b+v)))
            for i in (0, 2, 4):
                if not (pole and orbit_index == 0 and i == 0):
                    to_centers(*traversal[i], *traversal[(i + 1) % 6])
    if pole:
        assert t == k + 1 and len(triple) == 3
        edges.update(edge(center(x), n - 1) for x in cols if x != triple[2])
    return sorted(edges)


def main():
    rows = []
    for q in (17, 19, 23):
        k = q - 5
        first, stop = (q - 2) ** 2, q * q
        combined = sha256()
        exceptional = []
        for n in range(first, stop):
            edges = construct(q, n)
            v = verify(n, k, edges)
            ds, ones, cycles = graph_statistics(n, edges)
            assert ds == {k} and cycles == 0 and ones == v['pairs_with_one_common_neighbor']
            combined.update(f"{n} {k} {v['edge_list_sha256']}\n".encode())
            t, r = divmod(n, q)
            if r > t:
                exceptional.append(n)
        rows.append(dict(q=q, k=k, first=first, last=stop-1, orders=stop-first,
                         mixed_orders=exceptional, edge_digest_sha256=combined.hexdigest()))
    print(json.dumps(rows, indent=2))


if __name__ == '__main__':
    main()
