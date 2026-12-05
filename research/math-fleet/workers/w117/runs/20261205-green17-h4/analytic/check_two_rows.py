"""Verify the two-disjoint-progression certificate in each 85-cell band."""
from itertools import combinations, product

ROW_PAIRS = [[[68,1],[3,4]],[[68,1],[1,4]],[[68,1],[0,4]],[[68,1],[2,4]],[[68,1],[10,3]],[[68,1],[11,3]],[[68,1],[9,3]],[[26,1],[68,1]],[[40,1],[68,1]],[[11,1],[68,1]],[[0,2],[51,2]],[[3,2],[52,2]],[[17,2],[52,2]],[[18,2],[51,2]],[[68,1],[19,3]],[[23,1],[68,1]],[[68,1],[18,3]],[[68,1],[17,3]],[[2,3],[36,3]],[[68,1],[1,3]],[[68,1],[0,3]],[[3,5],[4,5]],[[2,5],[4,5]],[[2,5],[3,5]],[[1,5],[4,5]],[[1,5],[3,5]],[[1,5],[2,5]],[[0,5],[3,5]],[[0,5],[2,5]],[[0,5],[1,5]]]
def progression(a, d):
    cells = frozenset(a + j*d for j in range(17))
    assert d > 0 and min(cells) >= 0 and max(cells) < 85
    return cells

def main():
    witnesses = []
    for spec, other_spec in ROW_PAIRS:
        a, b = progression(*spec), progression(*other_spec)
        assert a.isdisjoint(b)
        witnesses.append(a | b)
    counts = [0] * (len(witnesses) + 1)
    for offsets in product(range(17), repeat=4):
        points = tuple(17*i+offset for i, offset in enumerate(offsets))
        if any(x+z == 2*y for x,y,z in combinations(points, 3)):
            counts[0] += 1
        else:
            i = next(j for j, union in enumerate(witnesses) if union.isdisjoint(points))
            counts[i+1] += 1
    assert sum(counts) == 17**4 and counts[0] == 7209
    print(f"{sum(counts)} tuples, {counts[0]} red triples, {sum(counts[1:])} with two disjoint avoiding progressions.")
    print(f"{len(ROW_PAIRS)} geometrically valid pairs. First-witness counts:", *counts[1:])

if __name__ == "__main__":
    main()
