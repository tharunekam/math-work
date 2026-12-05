"""Exhaust the ten-piece case on the 126-square for the N=51 instance.

The boundary needs at least eight distinct oblongs and at least one oblong is
interior, as proved in check_small_allocations.py. With eight on the boundary
each edge has one middle tile between its corners. With nine on the boundary
one edge has two middles and the other edges have one each. We enumerate both
cases. Run alongside check_small_allocations.py with Python 3.
"""

from collections import Counter
from functools import lru_cache

from check_small_allocations import MAX_K, SIDE, TARGET, Tile, area_subsets, one_oblong_hole, orientations


shapes = lru_cache(maxsize=None)(orientations)


def single_middle(first, last, edge, labels):
    span = SIDE - first.span(edge) - last.span(edge)
    for k in (span, span - 1):
        if k in labels:
            for tile in shapes(k):
                if tile.span(edge) == span:
                    yield tile


def last_edge(corners, labels, two_middles):
    bottom_left, _, _, top_left = corners
    if not two_middles:
        for middle in single_middle(top_left, bottom_left, 3, labels):
            yield (middle,), labels - {middle.k}
        return
    # A reflection across the horizontal center line interchanges these corners.
    if bottom_left.k < top_left.k:
        return
    gap = SIDE - top_left.height - bottom_left.height
    for k in labels:
        for lower in shapes(k):
            upper_height = gap - lower.height
            for j in (upper_height, upper_height - 1):
                if j == k or j not in labels:
                    continue
                for upper in shapes(j):
                    if upper.height == upper_height:
                        yield (lower, upper), labels - {k, j}


def rings(labels, two_middles):
    def extend(corners, middles, available):
        edge = len(middles)
        if edge == 3:
            for left, inside in last_edge(corners, available, two_middles):
                yield corners, middles, left, inside
            return
        for k in available:
            if not two_middles and k > corners[0].k:
                continue
            for corner in shapes(k):
                rest = available - {k}
                for middle in single_middle(corners[-1], corner, edge, rest):
                    yield from extend(corners + (corner,), middles + (middle,), rest - {middle.k})

    for k in labels:
        # In the first topology fix the largest corner at the origin and transpose.
        # In the second map the unique four-tile edge to the left. Keep both orientations.
        first = shapes(k) if two_middles else (Tile(k, k, k + 1),)
        for corner in first:
            yield from extend((corner,), (), labels - {k})


def perimeter(corners, middles, left):
    bl, br, tr, tl = corners
    bottom, right, top = middles
    pieces = [
        (bl, 0, 0), (br, SIDE - br.width, 0),
        (tr, SIDE - tr.width, SIDE - tr.height), (tl, 0, SIDE - tl.height),
        (bottom, bl.width, 0), (right, SIDE - right.width, br.height),
        (top, tl.width, SIDE - top.height),
    ]
    y = bl.height
    for tile in left:
        pieces.append((tile, 0, y))
        y += tile.height
    assert y == SIDE - tl.height
    filled = [0] * SIDE
    for tile, x, y in pieces:
        mask = ((1 << tile.width) - 1) << x
        if any(filled[i] & mask for i in range(y, y + tile.height)):
            return None
        for i in range(y, y + tile.height):
            filled[i] |= mask
    return filled


def interior_fits(filled, labels):
    if len(labels) == 1:
        return one_oblong_hole(filled, next(iter(labels)))
    side = len(filled)
    all_cells = (1 << side) - 1
    y = next((i for i, row in enumerate(filled) if row != all_cells), None)
    if y is None:
        return False
    holes = filled[y] ^ all_cells
    x = (holes & -holes).bit_length() - 1
    # The rectangle covering the first vacant cell must start exactly there.
    for k in labels:
        for tile in shapes(k):
            if x + tile.width > side or y + tile.height > side:
                continue
            mask = ((1 << tile.width) - 1) << x
            if any(filled[i] & mask for i in range(y, y + tile.height)):
                continue
            updated = filled[:]
            for i in range(y, y + tile.height):
                updated[i] |= mask
            if interior_fits(updated, labels - {k}):
                return True
    return False


def main():
    assert interior_fits([48, 48, 63, 63, 63, 63], {1, 2})
    assert not interior_fits([49, 48, 31, 63, 63, 63], {1, 2})
    counts = Counter()
    for labels in area_subsets(MAX_K, 10, TARGET):
        counts["subsets"] += 1
        for double in (False, True):
            boundary_size = 9 if double else 8
            for corners, middles, left, inside in rings(labels, double):
                counts[boundary_size, "perimeters"] += 1
                filled = perimeter(corners, middles, left)
                if filled is None:
                    continue
                counts[boundary_size, "nonoverlap"] += 1
                if interior_fits(filled, inside):
                    counts[boundary_size, "tilings"] += 1
                    print("Tilable subset:", sorted(labels), corners, middles, left, inside, flush=True)
    print("Area-compatible ten-piece subsets:", counts["subsets"])
    for size in (8, 9):
        print("Boundary pieces:", size)
        for metric in ("perimeters", "nonoverlap", "tilings"):
            print(metric, counts[size, metric])


if __name__ == "__main__":
    main()
