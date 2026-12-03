"""Independently enumerate all budget orbits left by the published 12-hole bound.

This checks finite integer bookkeeping only. It does not decide geometrical
realizability, invoke a SAT solver, or prove the imported geometric inequalities.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json

COORDS = ((0, 0), (0, 1), (1, 0), (1, 1))
EDGES = ((0, 1), (0, 2), (1, 3), (2, 3))
PUBLISHED_TWELVE = {
    "C": (3, 3, 3, 3),
    "F": (2, 3, 3, 4),
    "G": (2, 4, 3, 3),
    "J": (2, 3, 5, 2),
    "K": (2, 4, 4, 2),
}

def board_symmetries():
    result = set()
    for reflect in (False, True):
        for turns in range(4):
            # Store which old quadrant lands in each new quadrant.
            permutation = [None] * 4
            for old, (r, c) in enumerate(COORDS):
                if reflect:
                    c = 1 - c
                for _ in range(turns):
                    r, c = c, 1 - r
                permutation[COORDS.index((r, c))] = old
            result.add(tuple(permutation))
    assert len(result) == 8
    edges = {frozenset(e) for e in EDGES}
    for permutation in result:
        assert {frozenset((permutation[a], permutation[b])) for a, b in EDGES} == edges
    return sorted(result)

SYMMETRIES = board_symmetries()

def orbit(vector):
    return {
        tuple(vector[p[i]] for i in range(4)) + (vector[4],)
        for p in SYMMETRIES
    }

def enumerate_all():
    initial = set()
    for extra in product(range(8), repeat=4):
        cross = 7 - sum(extra)
        if cross >= 0:
            initial.add(tuple(2 + x for x in extra) + (cross,))
    assert len(initial) == 330
    adjacent = {v for v in initial if all(v[a] + v[b] >= 5 for a, b in EDGES)}
    assert len(adjacent) == 217
    old = {v for v in adjacent if sum(v[:4]) >= 11}
    assert len(old) == 215
    remaining = {v for v in adjacent if sum(v[:4]) >= 12}
    assert len(remaining) == 207
    groups = {}
    for vector in remaining:
        represented = orbit(vector)
        assert represented <= remaining
        key = min(represented)
        groups.setdefault(key, set()).add(vector)
    assert len(groups) == 40
    assert set().union(*groups.values()) == remaining
    assert sum(map(len, groups.values())) == len(remaining)
    for key, members in groups.items():
        assert members == orbit(key)
    published = {min(orbit(v + (3,))): label for label, v in PUBLISHED_TWELVE.items()}
    assert len(published) == 5
    assert {key for key in groups if key[4] == 3} == set(published)
    records = []
    for index, (key, members) in enumerate(sorted(groups.items(), key=lambda kv: (-kv[0][4], kv[0]))):
        records.append({
            "orbit_id": f"Q{index:02d}",
            "quadrants": list(key[:4]),
            "cross_holes": key[4],
            "quadrant_holes": sum(key[:4]),
            "orbit_size": len(members),
            "directed_members": [list(v) for v in sorted(members)],
            "published_twelve_label": published.get(key),
            "two_hole_corners": key[:4].count(2),
            "three_hole_corners": key[:4].count(3),
            "status": "geometric_realizability_unresolved_by_this_enumeration",
        })
    return {
        "schema": "a214294-35-budget-orbits-v1",
        "coordinate_order": ["NW", "NE", "SW", "SE", "central_cross"],
        "board_size": 35,
        "target_tiles": 242,
        "target_holes": 15,
        "assumed_geometric_constraints": {
            "each_quadrant_at_least": 2,
            "each_adjacent_pair_at_least": 5,
            "four_quadrants_at_least": 12,
            "central_cross_at_least": 0,
        },
        "scope": "Complete D4 classification of integer budgets satisfying the listed necessary conditions. No feasibility or impossibility claim for any board.",
        "d4_permutations_new_position_to_old": [list(p) for p in SYMMETRIES],
        "directed_count": len(remaining),
        "orbit_count": len(groups),
        "directed_counts_by_cross": dict(sorted(Counter(v[4] for v in remaining).items())),
        "orbit_counts_by_cross": dict(sorted(Counter(key[4] for key in groups).items())),
        "orbits": records,
    }

if __name__ == "__main__":
    result = enumerate_all()
    destination = Path(__file__).with_name("budget-orbits.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "output": str(destination),
        "directed_count": result["directed_count"],
        "orbit_count": result["orbit_count"],
        "directed_counts_by_cross": result["directed_counts_by_cross"],
        "orbit_counts_by_cross": result["orbit_counts_by_cross"],
    }, sort_keys=True))
    for item in result["orbits"]:
        print(item["orbit_id"], item["quadrants"], "X=" + str(item["cross_holes"]),
              "size=" + str(item["orbit_size"]), item["published_twelve_label"] or "")
