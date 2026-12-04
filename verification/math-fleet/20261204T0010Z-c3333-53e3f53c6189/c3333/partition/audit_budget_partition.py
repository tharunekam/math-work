#!/usr/bin/env python3
"""Independent finite budget and C3333 exclusion review; standard library only.

This checks the combinatorial consequence of explicit supplied geometric
bounds. It does not prove those bounds or certify any SAT solver result.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = "research/math-fleet/workers/w10/runs/20261203T1455Z-new-math"
PACKING = HERE.parent / "a214294-review" / RUN / "packing35"
ADJACENT = ((0, 1), (0, 2), (1, 3), (2, 3))
COORDINATES = ((0, 0), (0, 1), (1, 0), (1, 1))


def rotated(q):
    result = [None] * 4
    for index, (r, c) in enumerate(COORDINATES):
        result[COORDINATES.index((c, 1-r))] = q[index]
    return tuple(result)


def reflected(q):
    result = [None] * 4
    for index, (r, c) in enumerate(COORDINATES):
        result[COORDINATES.index((r, 1-c))] = q[index]
    return tuple(result)


def orbit(q):
    result = set()
    current = q
    for _ in range(4):
        result.add(current)
        result.add(reflected(current))
        current = rotated(current)
    assert current == q
    return result


def allowed(q):
    return (all(x >= 2 for x in q) and 12 <= sum(q) <= 15
            and all(q[a] != 2 or q[b] != 2 for a, b in ADJACENT))


def main():
    # q_i <= 9 follows from total <= 15 and the three other q_j >= 2.
    budgets = {q for q in product(range(2, 10), repeat=4) if allowed(q)}
    assert len(budgets) == 207
    by_representative = {}
    for q in sorted(budgets):
        images = orbit(q)
        assert images <= budgets
        representative = min(images)
        by_representative[representative] = images
    assert len(by_representative) == 40
    assert set().union(*by_representative.values()) == budgets
    assert sum(map(len, by_representative.values())) == len(budgets)
    assert all(len(images) in (1, 2, 4, 8) for images in by_representative.values())
    c3333 = (3, 3, 3, 3)
    assert by_representative[c3333] == {c3333}
    other = budgets - {c3333}
    assert len(other) == 206
    assert len(by_representative) - 1 == 39
    directed_counts = dict(sorted(Counter(15-sum(q) for q in budgets).items()))
    orbit_counts = dict(sorted(Counter(15-sum(q) for q in by_representative).items()))
    assert directed_counts == {0: 92, 1: 60, 2: 36, 3: 19}
    assert orbit_counts == {0: 16, 1: 12, 2: 7, 3: 5}

    # Recompute variable allocation only, independently of the solver/CNF
    # generator: a balanced count node allocates min(16, child lengths sum).
    next_variable = 2306
    def allocate_tree(size):
        nonlocal next_variable
        if size <= 1:
            return [None] * size
        left = allocate_tree(size // 2)
        right = allocate_tree(size - size // 2)
        width = min(16, len(left) + len(right))
        out = list(range(next_variable + 1, next_variable + width + 1))
        next_variable += width
        return out
    thresholds = [allocate_tree(289) for _ in range(4)]
    exclusion = [lit for bits in thresholds for lit in (-bits[2], bits[3])]
    stored = json.loads((PACKING / "strategy/general-budget-results/input.json").read_text())
    assert exclusion == stored["excluded_case_clause"]
    assert exclusion == [-3722, 3723, -5151, 5152, -6580, 6581, -8009, 8010]
    excluded = []
    for q in sorted(budgets):
        values = {variable: q[index] >= k+1 for index, bits in enumerate(thresholds)
                  for k, variable in enumerate(bits)}
        clause_holds = any(values[abs(lit)] == (lit > 0) for lit in exclusion)
        if not clause_holds:
            excluded.append(q)
        assert clause_holds == (q != c3333)
    assert excluded == [c3333]
    source_files = ["strategy/general_interface_model.py", "strategy/general_interface_search.py",
                    "strategy/general-budget-results/input.json", "totalizer_model.py"]
    result = {
        "status": "CONDITIONAL_COMBINATORIAL_COVERAGE_VERIFIED",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "source_repository": "tharunekam/math-work",
        "source_commit": "d29d7f9d190fbd19a99c676c38194ee0cb184cfe",
        "source_run": RUN,
        "assumptions_not_proved_by_this_review": [
            "Each quadrant has at least 2 holes.",
            "No adjacent pair of quadrants both has exactly 2 holes.",
            "Quadrant holes total at least 12 and total board holes equal 15.",
            "D4 transports physical packings and the prior constraints.",
            "Stored counter bits correctly express at-least thresholds."
        ],
        "quadrant_order": ["NW", "NE", "SW", "SE"],
        "directed_budgets": len(budgets), "d4_orbits": len(by_representative),
        "cross_hole_directed_counts": directed_counts, "cross_hole_orbit_counts": orbit_counts,
        "c3333": {"quadrant_holes": list(c3333), "cross_holes": 3,
                  "directed_budgets": 1, "d4_orbits": 1},
        "other39": {"directed_budgets": 206, "d4_orbits": 39},
        "exclusion_clause": exclusion,
        "exclusion_clause_false_exactly_on": [list(q) for q in excluded],
        "source_hashes": {name: sha256((PACKING / name).read_bytes()).hexdigest() for name in source_files},
        "reviewer_source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "orbits": [{"representative": list(q), "cross_holes": 15-sum(q),
                    "size": len(images), "directed_budgets": [list(x) for x in sorted(images)]}
                   for q, images in sorted(by_representative.items())],
        "official_checked": False, "unsat_certified": False,
        "full_root_solved": False,
        "scope": "Finite partition and exclusion semantics only, conditional on stated prior geometry/counter bounds. No branch is proved impossible here."
    }
    (HERE / "budget-partition-review.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ("status", "directed_budgets", "d4_orbits", "other39", "exclusion_clause")}))


if __name__ == "__main__":
    main()
