"""Orbit representatives of the tetrahedral excess profiles at f=33 and five odd ridges."""
from itertools import combinations, combinations_with_replacement
import sys

tetrahedra = [sum(1 << v for v in r) for r in combinations(range(9), 4)]
base = 31
odd = [base ^ (1 << v) for v in range(5)]

def signature(faces):
    # A tuple of membership masks on the two vertex-color classes completely
    # classifies an ordered list of subsets up to S5 x S4. Also quotient the
    # interchange of the added even-excess tetrahedra.
    versions = [faces] if len(faces) < 2 else [faces, tuple(reversed(faces))]
    keys = []
    for order in versions:
        rows = [sum(((r >> v) & 1) << j for j, r in enumerate(order)) for v in range(9)]
        keys.append((tuple(sorted(rows[:5])), tuple(sorted(rows[5:]))))
    return min(keys)

if __name__ == "__main__":
    for count in map(int,sys.argv[1:]):
        seen = set()
        for extra in combinations_with_replacement(tetrahedra, count):
            key=signature(extra)
            if key in seen: continue
            seen.add(key)
            print("33 0", *odd, *(r for r in extra for _ in range(2)))
