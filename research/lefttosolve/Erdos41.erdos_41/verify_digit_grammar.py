"""Check the four tagged base-4 projections and triple uniqueness exactly."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb

def projections(i, j):
    return (i, i + j, i + 3 * j, 2 * i + 3 * j)

def encode(i, j):
    word = "1" + "0" * (4*i) + "1" + "0" * (8*j) + "1" + "0" * (4*j) + "1" + "0" * (4*i)
    value = int(word, 4)
    assert value == sum(4 ** (4*x + tag) for tag, x in enumerate(projections(i,j)))
    return value

def main():
    directions = ((1, 0), (1, 1), (1, 3), (2, 3))
    for (a,b), (c,d) in combinations(directions, 2):
        assert a*d != b*c
    points = list(product(range(9), repeat=2))
    values = [encode(*p) for p in points]
    assert len(set(values)) == len(points)
    seen = set()
    for a,b,c in combinations_with_replacement(range(len(points)), 3):
        v = values[a]+values[b]+values[c]
        assert v not in seen
        seen.add(v)
        if a == 0 and b % 11 == 0:
            expected = [Counter(projections(*points[k])[tag] for k in (a,b,c)) for tag in range(4)]
            for tag in range(4):
                recovered = {j: (v >> (2*(4*j+tag))) & 3 for j in set(expected[tag])}
                assert recovered == expected[tag]
    assert len(seen) == comb(len(points)+2,3)
    print(f"{len(points)} encodings; {len(seen)} distinct unordered triple sums; six nonzero determinants")

if __name__ == "__main__":
    main()
