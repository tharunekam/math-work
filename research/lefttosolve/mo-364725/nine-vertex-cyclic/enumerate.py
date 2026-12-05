#!/usr/bin/env python3
"""Certify extension or a necessary mod-two obstruction for C7-orbits on nine vertices."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json

VERTICES = tuple(range(9))
EDGES = list(combinations(VERTICES, 2))
TRIANGLES = list(combinations(VERTICES, 3))
TETRAHEDRA = list(combinations(VERTICES, 4))
TRI_ID = {face: i for i, face in enumerate(TRIANGLES)}
TET_ID = {face: i for i, face in enumerate(TETRAHEDRA)}
TET_BOUNDARY = [[TRI_ID[t] for t in combinations(f, 3)] for f in TETRAHEDRA]


def permute(face, multiplier=1, translation=0, swap=False):
    def transform(i):
        if i < 7:
            return (multiplier*i + translation) % 7
        return 15-i if swap else i
    return tuple(sorted(transform(i) for i in face))


def family_orbits():
    left = set(TETRAHEDRA)
    orbits = []
    while left:
        f = min(left)
        orbit = sorted({permute(f, translation=t) for t in range(7)})
        assert len(orbit) == 7
        left.difference_update(orbit)
        orbits.append(orbit)
    assert len(orbits) == 18
    return orbits


ORBITS = family_orbits()
ORBIT_ID = {face: i for i, orbit in enumerate(ORBITS) for face in orbit}
ORBIT_BITS = [sum(1 << TET_ID[f] for f in orbit) for orbit in ORBITS]
NORMALIZER = [tuple(ORBIT_ID[permute(g[0], multiplier=a, swap=s)] for g in ORBITS)
              for a in range(1, 7) for s in (False, True)]
assert len(set(NORMALIZER)) == 12


def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def projected_boundary(faces, lower, apex):
    rows = [f for f in lower if apex not in f]
    positions = {f: i for i, f in enumerate(rows)}
    masks = []
    row_support = [0]*len(rows)
    for j, f in enumerate(faces):
        mask = 0
        for y in combinations(f, len(f)-1):
            if y in positions:
                i = positions[y]
                mask |= 1 << i
                row_support[i] |= 1 << j
        masks.append(mask)
    return masks, row_support


CHARTS = {v: projected_boundary(TETRAHEDRA, TRIANGLES, v) for v in (8, 7, 0)}
TRI_BOUNDARY, _ = projected_boundary(TRIANGLES, EDGES, 8)
TRI_SUPPORT = [sum(1 << i for i in boundary) for boundary in TET_BOUNDARY]


def rank_mod_two(columns):
    pivots = {}
    for y in columns:
        while y:
            j = y.bit_length() - 1
            old = pivots.get(j)
            if old is None:
                pivots[j] = y
                break
            y ^= old
    return len(pivots)


def cone_minor(forced, apex):
    # A different singleton row fixes each removed column. In removal order
    # the resulting minor is triangular and all diagonal entries are +1/-1.
    rows = CHARTS[apex][1]
    active = forced
    used = 0
    while active:
        before = active
        for i, row in enumerate(rows):
            s = row & active
            if s and not s & (s-1):
                active ^= s
                used |= 1 << i
        if before == active:
            return None
    return used


def classify(mask):
    amount = 7*mask.bit_count()
    if amount > 56:
        return "top_dimension", 0
    forced = sum(ORBIT_BITS[i] for i in bit_indices(mask))
    column_ids = list(bit_indices(forced))
    if rank_mod_two(CHARTS[8][0][i] for i in column_ids) < amount:
        return "top_kernel_mod2", 0
    forced_triangles = 0
    for i in column_ids:
        forced_triangles |= TRI_SUPPORT[i]
    if forced_triangles.bit_count() > 28 + amount:
        return "triangle_count", 0
    rank = rank_mod_two(TRI_BOUNDARY[i] for i in bit_indices(forced_triangles))
    if forced_triangles.bit_count() - rank > amount:
        return "middle_homology_mod2", 0
    for apex in (8, 7, 0):
        minor = cone_minor(forced, apex)
        if minor is not None:
            return f"cone_{apex}", minor
    return "unresolved", mask


def main():
    seen = set()
    classified = Counter()
    representatives = Counter()
    unresolved = []
    digest = sha256()
    for mask in range(1 << len(ORBITS)):
        if mask in seen:
            continue
        original = tuple(bit_indices(mask))
        related = {sum(1 << g[i] for i in original) for g in NORMALIZER}
        assert mask == min(related)
        seen.update(related)
        result, argument = classify(mask)
        classified[result] += len(related)
        representatives[result] += 1
        digest.update(f"{mask},{len(related)},{result},{argument}\n".encode())
        if result == "unresolved":
            unresolved.append(mask)
    assert len(seen) == (1 << 18) == sum(classified.values())
    record = {"vertex_count": 9, "dimension": 3, "tetrahedron_orbits": len(ORBITS),
              "total_families": len(seen), "normalizer_representatives": sum(representatives.values()),
              "families_by_outcome": dict(sorted(classified.items())),
              "representatives_by_outcome": dict(sorted(representatives.items())),
              "canonical_output_sha256": digest.hexdigest(), "unresolved_representatives": unresolved}
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
