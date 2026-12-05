"""Check centered degrees and face counts in the deterministic pair padding."""
from itertools import product

from fixed_edge_balance import Cube, lift


def defects(cube, graph):
    empty = opposite = full = 0
    for a, b in cube.faces:
        sides = graph & (a | b)
        empty += sides == 0
        opposite += sides == a or sides == b
        full += sides == a | b
    return empty, opposite, full


def pair_edges(small, large):
    """The portion of a padded graph in directions outside the old cube."""
    added = 0
    for i in range(small.n, large.n, 2):
        mask = 3 << i
        for x in large.vertices:
            direction = i + ((x & ~mask).bit_count() % 2)
            y = x ^ (1 << direction)
            if x < y:
                added |= large.bit[x, y]
    return added


def verify(n, k, cases):
    small, large = Cube(n), Cube(n + 2*k)
    graphs = {g for layers in cases for g in layers}
    stats = {g: defects(small, g) for g in graphs}
    assert all(f == 0 for _, _, f in stats.values())
    copies = {}
    for layer in range(1 << (2*k)):
        offset = layer << n
        for g in graphs:
            copies[layer, g] = sum(
                large.bit[x+offset, y+offset] for (x, y), b in small.bit.items() if g & b)
    new_edges = pair_edges(small, large)
    for layers in cases:
        padded = sum(copies[layer, g] for layer, g in enumerate(layers)) | new_edges
        if k == 1:
            assert padded == lift(small, large, layers)
        expected = tuple(sum(stats[g][j] for g in layers) for j in range(3))
        assert defects(large, padded) == (expected[0], expected[1] + k*2**(large.n-2), 0)
        for v, star in enumerate(large.stars):
            layer, x = divmod(v, 1 << n)
            old_degree = (small.stars[x] & layers[layer]).bit_count()
            assert 2*(star & padded).bit_count()-large.n == 2*old_degree-n
        assert padded.bit_count() == sum(g.bit_count() for g in layers) + k*2**(large.n-1)
    print(f"Q{n} to Q{large.n}: {len(cases)} layer assignments, "
          f"{len(cases)*len(large.vertices)} vertex degrees, "
          f"{len(cases)*len(large.faces)} squares")


if __name__ == "__main__":
    q2 = Cube(2)
    good2 = [g for g in range(16) if defects(q2, g)[2] == 0]
    verify(2, 1, list(product(good2, repeat=4)))
    q3 = Cube(3)
    good3 = [g for g in range(4096) if defects(q3, g)[2] == 0]
    verify(3, 1, [(g,)*4 for g in good3])
    verify(2, 2, [tuple(good2[(a+j*b) % len(good2)] for j in range(16))
                  for a in range(len(good2)) for b in range(len(good2))])
