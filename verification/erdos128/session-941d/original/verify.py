"""Finite graph enumeration shared by the independent replay and source-map census.

Adapted from W9061604 f-only-donors/verify.py, commit f6c146804c5acbc8fa660b9b99096536c457dcfa.
"""

FULL = (1 << 16) - 1
# F is the 16-edge obstruction in W160's two-patterns.json.
F = [(0,3),(0,4),(0,7),(1,4),(1,5),(2,6),(2,7),(3,5),
     (3,6),(3,9),(4,6),(4,9),(6,8),(7,10),(8,10),(9,10)]
CROWN_PAIRS = [(8,9), (11,12), (9,14), (12,15)]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def vega_edges():
    edges = set()
    for x in range(8):
        for y in range(x + 1, 8):
            if 3 <= (y - x) % 8 <= 5:
                edges.add((x, y))
        group = (8, 11) if x < 3 else (9, 12) if x < 6 else (10, 13)
        edges.update((x, y) for y in group)
    for x in range(6):
        edges.add(tuple(sorted((8 + x, 8 + (x + 1) % 6))))
    edges.update((x, 14) for x in (8, 10, 12))
    edges.update((x, 15) for x in (9, 11, 13, 14))
    return edges


def grotzsch_edges():
    edges = []
    for x in range(5):
        edges.extend(((x, (x + 1) % 5), (x + 5, (x + 1) % 5),
                      (x + 5, (x - 1) % 5), (x + 5, 10)))
    return edges


def neighbors(size, edges):
    masks = [0] * size
    for x, y in edges:
        masks[x] |= 1 << y
        masks[y] |= 1 << x
    return masks


def embedding_images(pattern, graph):
    """All image sets of injective edge-preserving maps; extra host edges are allowed."""
    pattern_adj = neighbors(11, pattern)
    order = []
    while len(order) < 11:
        used = sum(1 << v for v in order)
        order.append(max(bits(2047 ^ used), key=lambda v:
                         ((pattern_adj[v] & used).bit_count(), pattern_adj[v].bit_count(), -v)))
    host = neighbors(16, graph)
    earlier = {x: [y for y in order[:k] if pattern_adj[x] >> y & 1]
               for k, x in enumerate(order)}
    images, assignment = set(), [0] * 11

    def visit(index, used):
        if index == len(order):
            images.add(used)
            return
        x = order[index]
        allowed = FULL ^ used
        for y in earlier[x]:
            allowed &= host[assignment[y]]
        for target in bits(allowed):
            assignment[x] = target
            visit(index + 1, used | (1 << target))

    visit(0, 0)
    return images


def upward_closure(images):
    present = bytearray(FULL + 1)
    for m in images:
        present[m] = 1
    for v in range(16):
        bit = 1 << v
        for m in range(FULL + 1):
            if m & bit:
                present[m] |= present[m ^ bit]
    return present


