"""Check the four-window certificate without any mathematical software."""
from itertools import combinations, product

ROWS = [[8,4],[6,4],[39,2],[5,2],[23,3],[24,3],[22,3],[17,2],[18,2],[40,2],[28,1],[11,1],[1,4],[3,4],[45,1],[56,1],[15,1],[32,1]]

def main():
    cells = [set(range(a, a+17*d, d)) for a, d in ROWS]
    assert all(len(row) == 17 and min(row) >= 0 and max(row) < 73 for row in cells)
    counts = [0] * (len(cells) + 1)
    for offsets in product(range(17), repeat=4):
        points = tuple(17 * i + off for i, off in enumerate(offsets))
        if any(x + z == 2*y for x, y, z in combinations(points, 3)):
            counts[0] += 1
            continue
        missing = next(i for i, row in enumerate(cells) if row.isdisjoint(points))
        counts[missing+1] += 1
    assert sum(counts) == 17**4
    print(f"checked {sum(counts)} tuples, {counts[0]} red progressions, {sum(counts[1:])} disjoint-row witnesses")
    print("first-witness counts:", *counts[1:])

if __name__ == "__main__":
    main()
