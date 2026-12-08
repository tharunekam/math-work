"""Exact cover of a square corner with a two-cell open margin on its far edges."""
from itertools import combinations
import json


class Corner:
    def __init__(self, n):
        self.side = n
        width = n + 2
        self.mandatory = tuple(width * r + c for r in range(n) for c in range(n))
        self.pieces = []
        incidence = [[] for _ in range(width * width)]
        for i in range(n):
            for j in range(n):
                for a in (0, 2):
                    for b in (0, 2):
                        cells = {(i + a, j + k) for k in range(3)}
                        cells.update((i + k, j + b) for k in range(3))
                        if all(r >= n or c >= n for r, c in cells):
                            continue
                        coords = [width * r + c for r, c in cells]
                        piece = len(self.pieces)
                        self.pieces.append(sum(1 << z for z in coords))
                        for z in coords:
                            incidence[z].append(piece)
        self.at = [tuple(ids) for ids in incidence]
        self.conflicts = []
        for piece in self.pieces:
            self.conflicts.append(sum(1 << i for i, other in enumerate(self.pieces) if piece & other))
        self.options = [sum(1 << i for i in ids) for ids in self.at]
        self.nodes = 0

    def admits(self, holes):
        width = self.side + 2
        occupied = sum(1 << (r * width + c) for r, c in holes)
        blocked = sum(1 << i for i, mask in enumerate(self.pieces) if occupied & mask)
        return self.search(occupied, blocked)

    def search(self, occupied, blocked):
        self.nodes += 1
        best_len, best = len(self.pieces) + 1, None
        for point in self.mandatory:
            if (occupied >> point) & 1:
                continue
            choices = self.options[point] & ~blocked
            count = choices.bit_count()
            if count == 0:
                return False
            if count < best_len:
                best_len, best = count, choices
        if best is None:
            return True
        while best:
            bit = best & -best
            tile = bit.bit_length() - 1
            if self.search(occupied | self.pieces[tile], blocked | self.conflicts[tile]):
                return True
            best ^= bit
        return False


def main():
    narrow, wide = Corner(9), Corner(15)
    cells = [(r, c) for r in range(9) for c in range(9)]
    assert not narrow.admits(())
    assert not any(narrow.admits((p,)) for p in cells)
    pairs = [pair for pair in combinations(cells, 2) if narrow.admits(pair)]
    extensions = [pair for pair in pairs if wide.admits(pair)]
    assert len(pairs) == 46
    assert extensions == [((0, 0), (0, 2)), ((0, 0), (2, 0)),
                          ((0, 3), (3, 2)), ((2, 3), (3, 0))]
    print(json.dumps({"nine_corner_nodes": narrow.nodes, "fifteen_corner_nodes": wide.nodes,
                      "nine_feasible_pairs": len(pairs), "fifteen_feasible_pairs": extensions}))


if __name__ == "__main__":
    main()
