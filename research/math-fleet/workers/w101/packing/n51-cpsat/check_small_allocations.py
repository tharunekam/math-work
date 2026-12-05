"""Exclude at most nine oblongs on the 126-square for the N=51 instance.

Every edge needs at least three oblongs, since 2 * 52 < 126. Only the four
corner tiles can touch two edges. Thus at least eight tiles touch the boundary.
None of them covers the center, as 52 < 63. With nine pieces precisely one is
interior, each edge has three tiles, and each edge has one non-corner tile.
This program exhausts exactly that remaining nine-tile topology.

Run: python3 check_small_allocations.py
Verified output on 2026-12-05 UTC:
  7 tiles: 1 area-compatible subsets
  8 tiles: 78 area-compatible subsets
  9 tiles: 4106 area-compatible subsets
  19612 oriented perimeter candidates
  2610 nonoverlapping perimeter candidates
  0 exact nine-piece tilings

This proves no packing of this two-board instance uses at most nine pieces
on the smaller board. It does not decide larger allocations or the original
existence question.
"""

from dataclasses import dataclass
from functools import lru_cache


SIDE = 126
MAX_K = 51
TARGET = SIDE**2 // 2


@dataclass(frozen=True)
class Tile:
    k: int
    width: int
    height: int

    def span(self, edge):
        return self.width if edge % 2 == 0 else self.height


def orientations(k):
    return (Tile(k, k, k + 1), Tile(k, k + 1, k))


def half_area(k):
    return k * (k + 1) // 2


@lru_cache(None)
def reachable(k, count):
    """Bit i says whether count labels in 1..k have total half-area i."""
    if count == 0:
        return 1
    if k < count:
        return 0
    return reachable(k - 1, count) | (reachable(k - 1, count - 1) << half_area(k))


def area_subsets(k, count, target, chosen=()):
    if target < 0 or not (reachable(k, count) >> target) & 1:
        return
    if count == 0:
        yield frozenset(chosen)
        return
    yield from area_subsets(k - 1, count - 1, target - half_area(k), chosen + (k,))
    yield from area_subsets(k - 1, count, target, chosen)


def middle_tiles(first, last, edge, available):
    length = SIDE - first.span(edge) - last.span(edge)
    # The required length must be either k or k+1.
    for k in (length, length - 1):
        if k in available:
            for tile in orientations(k):
                if tile.span(edge) == length:
                    yield tile


def rings(labels):
    """Corners are bottom-left, bottom-right, top-right and top-left, in order."""
    def extend(corners, middles, available):
        edge = len(middles)
        if edge == 3:
            for middle in middle_tiles(corners[-1], corners[0], edge, available):
                interior, = available - {middle.k}
                yield corners, middles + (middle,), interior
            return
        for k in available:
            if k > corners[0].k:
                continue
            for corner in orientations(k):
                other = available - {k}
                for middle in middle_tiles(corners[-1], corner, edge, other):
                    yield from extend(corners + (corner,), middles + (middle,), other - {middle.k})

    for k in labels:
        # The largest corner can be placed at bottom-left, short side horizontal.
        yield from extend((Tile(k, k, k + 1),), (), labels - {k})


def perimeter_cells(corners, middles):
    bl, br, tr, tl = corners
    bottom, right, top, left = middles
    rectangles = [
        (bl, 0, 0), (br, SIDE - br.width, 0), (tr, SIDE - tr.width, SIDE - tr.height),
        (tl, 0, SIDE - tl.height), (bottom, bl.width, 0), (right, SIDE - right.width, br.height),
        (top, tl.width, SIDE - top.height), (left, 0, bl.height),
    ]
    filled = [0] * SIDE
    for tile, x, y in rectangles:
        if not (0 <= x <= SIDE - tile.width and 0 <= y <= SIDE - tile.height):
            return None
        mask = ((1 << tile.width) - 1) << x
        for index in range(y, y + tile.height):
            if filled[index] & mask:
                return None
            filled[index] |= mask
    return filled


def one_oblong_hole(filled, k):
    side = len(filled)
    missing = [((1 << side) - 1) ^ row for row in filled]
    y = next((i for i, row in enumerate(missing) if row), None)
    if y is None:
        return False
    x = (missing[y] & -missing[y]).bit_length() - 1
    for tile in orientations(k):
        if x + tile.width > side or y + tile.height > side:
            continue
        mask = ((1 << tile.width) - 1) << x
        if all(row == (mask if y <= i < y + tile.height else 0) for i, row in enumerate(missing)):
            return True
    return False


def main():
    # An independently specified 2x3 hole and a one-cell defect in that hole.
    assert one_oblong_hole([15, 9, 9, 9], 2)
    assert not one_oblong_hole([15, 9, 11, 9], 2)
    assert not reachable(MAX_K, 6) & (1 << TARGET)
    for count in (7, 8):
        print(f"{count} tiles: {sum(1 for _ in area_subsets(MAX_K, count, TARGET))} area-compatible subsets")
    subsets = perimeter = valid_rectangles = completions = 0
    for labels in area_subsets(MAX_K, 9, TARGET):
        subsets += 1
        for corners, middles, interior in rings(labels):
            perimeter += 1
            filled = perimeter_cells(corners, middles)
            if filled is not None:
                valid_rectangles += 1
                completions += one_oblong_hole(filled, interior)
    print(f"9 tiles: {subsets} area-compatible subsets")
    print(f"{perimeter} oriented perimeter candidates")
    print(f"{valid_rectangles} nonoverlapping perimeter candidates")
    print(f"{completions} exact nine-piece tilings")


if __name__ == "__main__":
    main()
