"""Independent, standard-library-only checks for the finite geodesic results.

This checker performs integer enumeration. It is not a Lean/kernel certificate
and does not establish that the six-cube witness is optimal.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path


MASKS_6 = [
    63, 6, 12, 52, 32, 56, 56, 40, 37, 18, 49, 36, 49, 2, 1, 16,
    13, 38, 4, 12, 34, 40, 9, 32, 38, 38, 5, 32, 33, 2, 1, 32,
    19, 20, 21, 24, 24, 10, 9, 16, 3, 6, 20, 20, 3, 16, 16, 0,
    12, 10, 12, 4, 11, 2, 8, 8, 3, 4, 1, 4, 1, 2, 1, 0,
]


def minimum_transitive_triples(d: int) -> int:
    r = d // 2
    return (2 * r + 1) * r * (r - 1) // 2 if d % 2 else r * (r - 1) ** 2


def balanced_tournament(d: int) -> set[tuple[int, int]]:
    # For even d, delete the last vertex of the regular tournament on d+1.
    odd_order = d if d % 2 else d + 1
    r = odd_order // 2
    return {(i, j) for i in range(d) for j in range(d)
            if 1 <= (j - i) % odd_order <= r}


def three_layer_construction(m: int, d: int) -> set[tuple[int, int]]:
    """Return the sharp construction, vertices encoded by coordinate bitmasks."""
    assert 0 <= d <= m
    tournament = balanced_tournament(d)
    edges = {(0, i) for i in range(d)}
    for i in range(d):
        for j in range(m):
            if j >= d or (i, j) in tournament:
                edges.add((1 << i, j))
    for triple in itertools.combinations(range(m), 3):
        active = [i for i in triple if i < d]
        k = len(active)
        terminal = sum(1 << i for i in triple)
        tops: list[tuple[int, int]] = []
        if k == 1:
            i = active[0]
            j = next(j for j in triple if j != i)
            other = next(x for x in triple if x not in (i, j))
            tops = [((1 << i) | (1 << j), other)]
        elif k == 2:
            i, j = active
            if (j, i) in tournament:
                i, j = j, i
            closed = next(x for x in triple if x >= d)
            tops = [((1 << j) | (1 << closed), i),
                    ((1 << i) | (1 << j), closed)]
        elif k == 3:
            sources = [i for i in triple if all(
                (i, j) in tournament for j in triple if j != i)]
            if sources:
                i = sources[0]
                j, h = [x for x in triple if x != i]
                tops = [(terminal ^ (1 << i), i),
                        ((1 << i) | (1 << j), h)]
            else:
                tops = [(terminal ^ (1 << i), i) for i in triple]
        edges.update(tops)
    return edges


def check_cube(n: int, edges: set[tuple[int, int]]) -> dict:
    assert all(0 <= s < 2 ** n and 0 <= i < n and not s & (1 << i)
               for s, i in edges)
    checked_faces = 0
    for s in range(1 << n):
        for i, j in itertools.combinations(
                [i for i in range(n) if not s & (1 << i)], 2):
            checked_faces += 1
            assert not all(e in edges for e in
                           [(s, i), (s, j), (s | (1 << i), j),
                            (s | (1 << j), i)])
    counts = [0] * (1 << n)
    counts[0] = 1
    for s in range(1 << n):
        for i in range(n):
            if (s, i) in edges:
                counts[s | (1 << i)] += counts[s]
    return {"vertices": 2 ** n, "retained_edges": len(edges),
            "faces_checked": checked_faces, "complete_faces": 0,
            "path_counts_by_rank": [sum(c for s, c in enumerate(counts)
                                       if s.bit_count() == k)
                                    for k in range(n + 1)],
            "path_counts_by_vertex": counts}


def main() -> dict:
    edges6 = {(s, i) for s, mask in enumerate(MASKS_6)
              for i in range(6) if mask & (1 << i)}
    witness6 = check_cube(6, edges6)
    surviving_orders = []
    for order in itertools.permutations(range(6)):
        s = 0
        for i in order:
            if (s, i) not in edges6:
                break
            s += 1 << i
        else:
            surviving_orders.append(order)
    assert len(surviving_orders) == witness6["path_counts_by_vertex"][-1] == 73
    assert witness6["faces_checked"] == 240
    witness6.update({"permutations_checked": math.factorial(6),
                     "surviving_permutations": len(surviving_orders),
                     "outgoing_masks": MASKS_6,
                     "lower_bound_only": True})

    tournament_tests = []
    for d in range(7):
        pairs = list(itertools.combinations(range(d), 2))
        minimum = math.inf
        for bits in range(1 << len(pairs)):
            degrees = [0] * d
            for b, (i, j) in enumerate(pairs):
                degrees[j if bits & (1 << b) else i] += 1
            count = sum(a * (a - 1) // 2 for a in degrees)
            minimum = min(minimum, count)
        assert minimum == minimum_transitive_triples(d)
        tournament_tests.append({"d": d, "labelled_tournaments": 1 << len(pairs),
                                 "minimum_transitive_triples": minimum})

    construction_tests = []
    for m in range(3, 11):
        for d in range(m + 1):
            result = check_cube(m, three_layer_construction(m, d))
            expected = d * math.comb(m - 1, 2) - minimum_transitive_triples(d)
            assert result["path_counts_by_rank"][3] == expected
            assert result["path_counts_by_rank"][1] == d
            expected2 = d * (m - 1) - math.comb(d, 2)
            assert result["path_counts_by_rank"][2] == expected2
            construction_tests.append({"m": m, "d": d,
                                       "length_3_paths": expected,
                                       "complete_faces": 0})
    return {"formal_verification": False,
            "witness6": witness6,
            "tournament_exhaustive_checks": tournament_tests,
            "sharp_construction_checks": construction_tests,
            "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


if __name__ == "__main__":
    result = main()
    Path(__file__).with_name("finite-checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"witness_paths": result["witness6"]["surviving_permutations"],
                      "witness_faces_checked": result["witness6"]["faces_checked"],
                      "tournament_orders_checked": len(result["tournament_exhaustive_checks"]),
                      "sharp_construction_cases_checked": len(result["sharp_construction_checks"]),
                      "script_sha256": result["script_sha256"],
                      "formal_verification": False}, indent=2))
