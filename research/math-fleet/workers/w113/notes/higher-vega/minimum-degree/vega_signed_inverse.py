"""Signed inverse and degree-one-third vertices for the four original Vega hosts."""
from itertools import product


def vega_dual(index, delete_y=False, delete_core=False):
    i = index
    assert i >= 2
    core_size = 3 * i - 1
    vertices = list(range(core_size + 8))
    upper = 2 * i - 1
    x, y = core_size + 6, core_size + 7
    ring = list(range(core_size, x))
    size = len(vertices)
    dual = [[0] * size for _ in vertices]

    def symmetric(u, v, value):
        dual[u][v] = dual[v][u] = value

    for v in range(core_size):
        symmetric(v, v, 1)
        symmetric(v, (v + i) % core_size, 1)
        for offset, z in enumerate(ring):
            if v == 0 and offset % 3 != 0:
                continue
            if v == upper and offset % 3 != 1:
                continue
            symmetric(v, z, 1)
    symmetric(0, upper, -1)
    for r, u in enumerate(ring):
        for s, v in enumerate(ring):
            value = i - 1
            if r == s and r % 3 != 2:
                value += 1
            if r % 3 == 2 and (r + 3) % 6 == s:
                value -= 1
            symmetric(u, v, value)
        symmetric(u, x if r % 2 == 0 else y, 1)
    symmetric(x, x, 1)
    symmetric(y, y, 1)
    symmetric(x, y, -1)
    mass = [sum(row) // 3 for row in dual]
    assert all(sum(row) == 3 * v for row, v in zip(dual, mass))
    cuts = ([y] if delete_y else []) + ([upper] if delete_core else [])
    for z in cuts:
        column = dual[z][:]
        assert column[z] == mass[z] == 1
        for u in vertices:
            mass[u] -= column[u]
            for v in vertices:
                dual[u][v] -= column[u] * column[v]
    live = [v for v in vertices if v not in cuts]
    pairs = []
    if not delete_core:
        pairs.append((live.index(0), live.index(upper)))
    if not delete_y:
        pairs.append((live.index(x), live.index(y)))
    return live, [mass[v] for v in live], [[dual[u][v] for v in live] for u in live], pairs


def boundary_rays(dual, pairs):
    """Generate the extreme b-rays of b >= 0 and D b >= 0, before normalization."""
    n = len(dual)
    special = {v for pair in pairs for v in pair}
    answer = []
    for p, q in pairs:
        b = [0] * n
        b[p] = b[q] = 1
        answer.append(b)
    for j in range(n):
        if j in special:
            continue
        options = []
        for p, q in pairs:
            choices = [None]
            if dual[p][j] > 0:
                choices.append((q, dual[p][j]))
            if dual[q][j] > 0:
                choices.append((p, dual[q][j]))
            options.append(choices)
        for ends in product(*options):
            b = [0] * n
            b[j] = 1
            for choice in ends:
                if choice is not None:
                    v, amount = choice
                    b[v] = amount
            answer.append(b)
    return answer


def verify(last):
    from fractions import Fraction
    from verify_degree_threshold import original_rows
    from vega_degree_vertices import degree_vertices
    count = identities = signed = rays_total = old_vertices = 0
    for i in range(2, last + 1):
        rows = original_rows(i)
        for mu, nu in product(range(2), repeat=2):
            live, mass, dual, pairs = vega_dual(i, mu, nu)
            k = 9 * i - 6 - mu - nu
            n = len(live)
            assert min(mass) > 0 and sum(mass) == 3 * k - 1
            negative = {(p,q) for a,b in pairs for p,q in [(a,b),(b,a)]}
            assert {(p,q) for p in range(n) for q in range(n) if dual[p][q] < 0} == negative
            for p, v in enumerate(live):
                neighbors = [j for j,u in enumerate(live) if rows[v] >> u & 1]
                assert sum(mass[j] for j in neighbors) == k
                for j in range(n):
                    assert sum(dual[a][j] for a in neighbors) == mass[j] + int(p == j)
            count += 1
            identities += n * n
            signed += len(negative)
            b_rays = boundary_rays(dual, pairs)
            expected = 3 * i + (21 if not mu and not nu else 11 if mu + nu == 1 else 5)
            assert len(b_rays) == expected
            rays_total += len(b_rays)
            if i <= 7:
                actual = set()
                for b in b_rays:
                    z = [sum(a*v for a,v in zip(row,b)) for row in dual]
                    assert min(z) >= 0 and sum(z) == 3 * sum(u*v for u,v in zip(mass,b))
                    actual.add(tuple(Fraction(v,sum(z)) for v in z))
                independent, _ = degree_vertices(rows,live,Fraction(1,3))
                assert actual == set(independent) and len(actual) == expected
                old_vertices += len(actual)
    return dict(first_index=2,last_index=last,variants=count,adjacency_dual_entries=identities,
                negative_entries=signed,degree_one_third_vertices=rays_total,
                independently_enumerated_vertices=old_vertices)


if __name__ == "__main__":
    import json
    import sys
    print(json.dumps(verify(int(sys.argv[1]) if len(sys.argv)>1 else 30), sort_keys=True))
