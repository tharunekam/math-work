"""Reproduce the shallow edge-exclusion tables for physical strip depths 3 and 5."""
from itertools import product
import json

PAIRS = [((0, 0), (0, 2)), ((0, 0), (2, 0)),
         ((0, 3), (3, 2)), ((3, 0), (2, 3))]


class Strip:
    def __init__(self, depth):
        self.depth = depth
        self.required = (1 << depth) - 1
        self.at = [[] for _ in range(depth)]
        self.optional = []
        for start, off, end in product(range(depth), (0, 2), (0, 2)):
            band = 1 << (start + off)
            tile = [band, band, band]
            tile[end] = 7 << start
            if not tile[0] & self.required:
                self.optional.append(tile)
            for row in range(depth):
                if tile[0] & (1 << row):
                    self.at[row].append(tile)

    def next(self, frontier, holes):
        output = set()

        def extend(i, a, b, c):
            if i == len(self.optional):
                output.add((b, c))
                return
            extend(i + 1, a, b, c)
            left, middle, right = self.optional[i]
            if not (a & left or b & middle or c & right):
                extend(i + 1, a | left, b | middle, c | right)

        def fill(a, b, c):
            missing = self.required & ~a
            if not missing:
                extend(0, a, b, c)
                return
            row = (missing & -missing).bit_length() - 1
            for left, middle, right in self.at[row]:
                if not (a & left or b & middle or c & right):
                    fill(a | left, b | middle, c | right)

        for a, b in frontier:
            if not a & holes:
                fill(a | holes, b, 0)
        return output

    def prefix(self, pair, width):
        frontier = {(0, 0)}
        for x in range(width):
            holes = sum(1 << row for col, row in pair if col == x and row < self.depth)
            frontier = self.next(frontier, holes)
        return frontier

    def join(self, left, right):
        for a, b in left:
            for u, v in product(range(4), repeat=2):
                rx = (self.required & ~b) | (u << self.depth)
                ry = (self.required & ~a) | (v << self.depth)
                if not (b & rx or a & ry) and (rx, ry) in right:
                    return True
        return False


def measure(depth):
    strip = Strip(depth)
    left = [strip.prefix(pair, 15) for pair in PAIRS]
    right = [strip.prefix(pair, 13) for pair in PAIRS]
    initial = [set(state) for state in left]
    table = []
    for width in range(30, 37):
        rows = [sum(1 << i for i, end in enumerate(right) if strip.join(start, end))
                for start in left]
        table.append({"width": width, "size": list(map(len, left)),
                      "right_sets": list(map(len, right)), "rows": rows})
        if width < 36:
            left = [strip.next(state, 0) for state in left]
    if left != initial:
        raise ValueError("state equality did not hold")
    for row in table:
        if depth == 5 and row["width"] % 6:
            possible = [bool(mask) for mask in row["rows"]]
            assert not any(possible[i] and possible[i ^ 1] for i in range(4))
    return {"depth": depth, "equal": True, "rows": table}


if __name__ == "__main__":
    print(json.dumps([measure(3), measure(5)], indent=2))
