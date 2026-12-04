"""Exhaust the four full block orbits of a semiregular C33 on 66 directions."""
from itertools import combinations
from math import gcd
import json


def normalized(points):
    return min(tuple(sorted((x-z) % 33 for x in points)) for z in points)


def shapes(size):
    for rest in combinations(range(1, 33), size-1):
        points = (0,) + rest
        if normalized(points) != points:
            continue
        differences = [min(b-a, 33-b+a) for a, b in combinations(points, 2)]
        if 11 not in differences and len(set(differences)) == len(differences):
            yield points, set(differences)


def candidates(size, bits):
    result = []
    for a, aa in shapes(size):
        for b, bb in shapes(6-size):
            for shift in range(33):
                shifted = tuple(sorted((z+shift) % 33 for z in b))
                cross = {(y-x) % 33 for x in a for y in shifted}
                if len(cross) != size*(6-size) or any(z % 11 == 0 for z in cross):
                    continue
                entries = [("A", d) for d in aa] + [("B", d) for d in bb] + [("X", d) for d in cross]
                mask = sum(bits[e] for e in entries)
                assert mask.bit_count() == 15
                result.append((shifted, mask))
    return result


def main():
    keys = [(g, d) for g in ("A", "B") for d in range(1,17) if d != 11]
    keys += [("X", d) for d in range(33) if d % 11]
    bits = {e: 1 << i for i, e in enumerate(keys)}
    assert len(bits) == 60
    first, third, fourth = [candidates(a, bits) for a in (1,3,4)]
    three_masks = {m for _, m in third}
    four_masks = {m for _, m in fourth}
    full = (1 << 60) - 1
    # Independently index by the three-and-three block, then pair up the
    # four-and-two blocks. Distinct coordinate realizations with equal masks
    # give the same yes/no result for a disjoint exact cover.
    visited = set()
    representatives = 0
    completions = 0
    for points, first_mask in first:
        if points in visited:
            continue
        representatives += 1
        for u in range(1, 33):
            if gcd(u, 33) == 1:
                for shift in (0, 11, 22):
                    visited.add(tuple(sorted((u*x+shift) % 33 for x in points)))
        other = [q for q in four_masks if not q & first_mask]
        for left, right in combinations(other, 2):
            if not left & right and (full ^ (first_mask | left | right)) in three_masks:
                completions += 1
    data = {"block_counts": list(map(len, (first, third, fourth))),
            "anchor_representatives": representatives, "compatible_mask_covers": completions}
    assert data == {"block_counts":[5580,70380,44820], "anchor_representatives":93,
                    "compatible_mask_covers":0}
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
