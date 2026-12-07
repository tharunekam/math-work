"""Necessary cyclic-diagonal coloring conditions for integer rectangle tilings."""

from functools import cache, lru_cache


@cache
def kernel(modulus, width, height):
    """Return d * (cell counts by x+y mod d) minus area, residuewise."""
    counts = [0] * modulus
    w, h = width % modulus, height % modulus
    for x in range(w):
        for y in range(h):
            counts[(x + y) % modulus] += 1
    return tuple(modulus * count - w * h for count in counts)


@lru_cache(maxsize=32768)
def interval_capacities(charges):
    """Maximal cyclic interval sum, indexed by interval length minus one."""
    d = len(charges)
    scores = [0] * d
    maxima = []
    for length in range(1, d):
        for start in range(d):
            scores[start] += charges[(start + length - 1) % d]
        maxima.append(max(scores))
    return tuple(maxima)


def add_rectangle(charges, x, y, w, h, slope):
    """Add the counts for x+y or x-y on the stated rectangle."""
    d = len(charges)
    q = kernel(d, w, h)
    offset = x + y if slope == 1 else x - y - (h - 1)
    offset %= d
    for i, count in enumerate(q):
        charges[(offset + i) % d] += count


def area_components(heights):
    """Disjoint remaining regions separated by completely filled columns."""
    components = []
    for columns in heights:
        side = len(columns)
        start = 0
        while start < side:
            while start < side and columns[start] == side:
                start += 1
            runs = []
            while start < side and columns[start] < side:
                end = start + 1
                while end < side and columns[end] == columns[start]:
                    end += 1
                runs.append((start, columns[start], end-start, side-columns[start]))
                start = end
            if runs:
                components.append(runs)
    return components


def diagonal_obstruction(components, labels, moduli=(3, 4, 5, 7, 8, 11)):
    """Return a necessary inequality violated by the residual packing, if any.

    Each region may choose its own maximizing phase AND its own diagonal slope.
    A whole tile has one common cyclic spectrum up to translation for either
    orientation and either slope. Each tile belongs to exactly one region.
    """
    for d in moduli:
        tile_caps = [interval_capacities(kernel(d, k, k+1)) for k in labels]
        available = [sum(c[i] for c in tile_caps) for i in range(d-1)]
        needed = [0] * (d-1)
        for region in components:
            both = []
            for slope in (1, -1):
                q = [0] * d
                for x, y, w, h in region:
                    add_rectangle(q, x, y, w, h, slope)
                both.append(interval_capacities(tuple(q)))
            for i in range(d-1):
                needed[i] += max(both[0][i], both[1][i])
        for i in range(d-1):
            if needed[i] > available[i]:
                return dict(modulus=d, length=i+1, demand=needed[i], capacity=available[i])
    return None


def self_test():
    for d in range(2, 12):
        for w in range(1, 17):
            for h in range(1, 17):
                for slope, x0, y0 in ((1, 7, 3), (-1, 5, 8)):
                    counts = [0] * d
                    for x in range(x0, x0+w):
                        for y in range(y0, y0+h):
                            counts[(x + slope*y) % d] += 1
                    direct = tuple(d*c-w*h for c in counts)
                    via = [0] * d
                    add_rectangle(via, x0, y0, w, h, slope)
                    assert direct == tuple(via)
                    assert interval_capacities(direct) == interval_capacities(kernel(d, h, w))
    # These three distinct rectangles have exactly the requested square area.
    labels = (3, 8, 15)
    assert sum(k*(k+1) for k in labels) == 18**2
    assert diagonal_obstruction([[(0, 0, 18, 18)]], labels, (4,)) == {
        "modulus": 4, "length": 1, "demand": 4, "capacity": 0}
    assert area_components([[2, 3, 0]]) == [[(0, 2, 1, 1)], [(2, 0, 1, 3)]]


if __name__ == "__main__":
    self_test()
    print("Integer kernel, cyclic intervals, and a distinct-label obstruction verified.")
