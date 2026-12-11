#!/usr/bin/env python3
"""Supplemental exact finite review of the registered Erdős 64 H2 models.

This uses Python integer, Boolean and finite-set operations. It is not a Lean
verdict and does not replace the registered theorem's kernel-checked proof.
"""

from __future__ import annotations

import argparse
from collections import Counter, deque
from hashlib import sha1, sha256
from itertools import combinations
import json
from pathlib import Path
import re


N = 35
EXPECTED_BLOB = "c8d6e2b17edd334aca4e02370ba035aa93f27e95"
REGISTERED_TARGET = (
    "OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2"
)


def git_blob(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def parse_models(source: str) -> tuple[list[list[int]], list[list[int]], str]:
    h2 = source.split("def H2 : Prop :=", 1)[1].split(
        "theorem no_moore_matrix", 1
    )[0]
    b_part = h2.split("let b :", 1)[1].split("let c :", 1)[0]
    c_part = h2.split("let c :", 1)[1].split("∀ R :", 1)[0]

    def vectors(part: str) -> list[list[int]]:
        out = []
        for match in re.finditer(r"#v\[([^\]]+)\]", part):
            assert re.fullmatch(r"[\d,\s]+", match.group(1))
            out.append([int(x) for x in match.group(1).split(",")])
        assert len(out) == 3
        assert all(len(v) == N and all(0 <= x < N for x in v) for v in out)
        return out

    return vectors(b_part), vectors(c_part), h2


def relation(b: list[int], c: list[int]) -> list[list[bool]]:
    # Literal orientation from H2: model point x, model line y.
    return [[y == x or y == b[x] or y == c[x] for y in range(N)] for x in range(N)]


def linked_relation(R: list[list[bool]]) -> list[list[bool]]:
    # This is the statement's exact definition of linked, not the incidence
    # graph's adjacency relation and not a transposed interpretation.
    return [
        [x != y and any(R[x][z] and R[y][z] for z in range(N)) for y in range(N)]
        for x in range(N)
    ]


def intersection_check(neighbors: list[set[int]]) -> dict:
    hist = Counter()
    failures = []
    for x, y in combinations(range(N), 2):
        common = sorted(neighbors[x] & neighbors[y])
        hist[len(common)] += 1
        if len(common) > 1:
            # x != y, and any two of these witnesses instantiate the exact
            # universal uniqueness premise with a != b.
            failures.append({"x": x, "y": y, "a": common[0], "b": common[1]})
    return {
        "checked_unordered_pairs": N * (N - 1) // 2,
        "equivalent_ordered_pairs": N * (N - 1),
        "intersection_size_histogram": dict(sorted(hist.items())),
        "maximum_common_neighbors": max(hist),
        "passes": not failures,
        "failure_witnesses": failures,
    }


def check_premises(R: list[list[bool]]) -> dict:
    row_degrees = [sum(row) for row in R]
    col_degrees = [sum(R[x][z] for x in range(N)) for z in range(N)]
    row_neighbors = [{z for z in range(N) if R[x][z]} for x in range(N)]
    L = linked_relation(R)
    linked_neighbors = [{y for y in range(N) if L[x][y]} for x in range(N)]
    incidence_unique = intersection_check(row_neighbors)
    linked_unique = intersection_check(linked_neighbors)
    frame_failures = []
    for x in range(N):
        for j in range(3):
            expected = x == 0 or x == 2 * j + 1 or x == 2 * j + 2
            if R[x][j] != expected:
                frame_failures.append({"x": x, "j": j, "actual": R[x][j], "expected": expected})
    conditions = {
        "rows_have_degree_3": all(d == 3 for d in row_degrees),
        "columns_have_degree_3": all(d == 3 for d in col_degrees),
        "incidence_common_column_uniqueness": incidence_unique["passes"],
        "linked_common_neighbor_uniqueness": linked_unique["passes"],
        "normalized_first_three_columns": not frame_failures,
    }
    return {
        "conditions": conditions,
        "all_five_H2_premises": all(conditions.values()),
        "row_degrees": row_degrees,
        "column_degrees": col_degrees,
        "linked_degrees": [len(s) for s in linked_neighbors],
        "incidence_pair_check": incidence_unique,
        "linked_pair_check": linked_unique,
        "frame_cells_checked": 3 * N,
        "frame_failure_count": len(frame_failures),
        "first_frame_failure": frame_failures[:1],
    }


def inverse(p: list[int]) -> list[int]:
    assert sorted(p) == list(range(N))
    q = [0] * N
    for i, x in enumerate(p):
        q[x] = i
    return q


def normalize(R: list[list[bool]]) -> tuple[list[int], list[int], list[list[bool]]]:
    # New labels -> original labels. Root is original point 0.
    first_columns = [z for z in range(N) if R[0][z]]
    assert len(first_columns) == 3
    sigma = [0]
    for z in first_columns:
        others = [x for x in range(1, N) if R[x][z]]
        assert len(others) == 2
        sigma.extend(others)
    assert len(set(sigma)) == 7
    sigma += [x for x in range(N) if x not in sigma]
    tau = first_columns + [z for z in range(N) if z not in first_columns]
    assert sorted(sigma) == sorted(tau) == list(range(N))
    B = [[R[sigma[x]][tau[z]] for z in range(N)] for x in range(N)]
    return sigma, tau, B


def graph_review(R: list[list[bool]]) -> dict:
    # Incidence graph: point x is x; line z is 35+z. No same-side edges.
    graph = [set() for _ in range(2 * N)]
    edges = []
    for x in range(N):
        for z in range(N):
            if R[x][z]:
                u, v = x, N + z
                graph[u].add(v)
                graph[v].add(u)
                edges.append((u, v))

    def bfs(start: int, forbidden: tuple[int, int] | None = None):
        distance = {start: 0}
        previous = {start: None}
        queue = deque([start])
        while queue:
            u = queue.popleft()
            for v in sorted(graph[u]):
                if forbidden is not None and {u, v} == set(forbidden):
                    continue
                if v not in distance:
                    distance[v] = distance[u] + 1
                    previous[v] = u
                    queue.append(v)
        return distance, previous

    distances = [bfs(x)[0] for x in range(2 * N)]
    girth = None
    cycle = None
    for u, v in edges:
        dist, previous = bfs(u, (u, v))
        if v in dist and (girth is None or dist[v] + 1 < girth):
            girth = dist[v] + 1
            path = [v]
            while path[-1] != u:
                path.append(previous[path[-1]])
            cycle = list(reversed(path)) + [u]
    assert cycle is not None and len(set(cycle[:-1])) == girth
    assert all(v in graph[u] for u, v in zip(cycle, cycle[1:]))
    return {
        "vertices": 2 * N,
        "edges": len(edges),
        "all_degrees_3": all(len(s) == 3 for s in graph),
        "connected": all(len(d) == 2 * N for d in distances),
        "bipartite_by_construction": all((u < N) != (v < N) for u, v in edges),
        "girth": girth,
        "shortest_cycle_witness": cycle,
        "vertex_encoding": "Point x = x; line z = 35+z",
        "diameter": max(max(d.values()) for d in distances),
        "distance_histogram_from_point_0": dict(sorted(Counter(distances[0].values()).items())),
        "method": "All-vertex BFS for connectivity/diameter; delete each edge and BFS its endpoints for girth.",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, default=Path(__file__).with_name("registered-parent.lean"))
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("review.json"))
    args = parser.parse_args()
    data = args.source.read_bytes()
    assert git_blob(data) == EXPECTED_BLOB, "registered source bytes changed"
    b_vectors, c_vectors, h2 = parse_models(data.decode("utf-8"))
    records = []
    for t, (b, c) in enumerate(zip(b_vectors, c_vectors)):
        assert sorted(b) == sorted(c) == list(range(N))
        assert all(len({x, b[x], c[x]}) == 3 for x in range(N))
        R = relation(b, c)
        original = check_premises(R)
        assert all(v for k, v in original["conditions"].items() if k != "normalized_first_three_columns")
        sigma, tau, normalized = normalize(R)
        checked = check_premises(normalized)
        assert checked["all_five_H2_premises"]
        p, ell = inverse(sigma), inverse(tau)
        # Actual H2 conclusion for flip=false. Test every x,y, not just the
        # required implication: full relation equality also follows here.
        conclusion = all(not R[x][y] or normalized[p[x]][ell[y]] for x in range(N) for y in range(N))
        equality = all(R[x][y] == normalized[p[x]][ell[y]] for x in range(N) for y in range(N))
        assert conclusion and equality
        records.append({
            "model_index_t": t,
            "b_literal": b,
            "c_literal": c,
            "b_and_c_are_permutations": True,
            "three_matchings_are_pointwise_disjoint": True,
            "original_structural_premises": original,
            "normalization": {
                "definition": "R_normalized(x,z) = R_literal(sigma[x], tau[z])",
                "sigma_new_row_to_original_row": sigma,
                "tau_new_column_to_original_column": tau,
                "root_original_point": sigma[0],
                "first_three_original_columns": tau[:3],
                "first_three_normalized_column_supports": [[x for x in range(N) if normalized[x][j]] for j in range(3)],
                "normalized_row_supports": [[z for z in range(N) if normalized[x][z]] for x in range(N)],
            },
            "normalized_exact_H2_premises": checked,
            "H2_conclusion_witness": {
                "t": t,
                "flip": False,
                "p_model_row_to_normalized_row": p,
                "l_model_column_to_normalized_column": ell,
                "implication_checked_for_all_1225_pairs": conclusion,
                "stronger_full_relation_equality_checked": equality,
            },
            "incidence_graph": graph_review(R),
        })
    output = {
        "review_kind": "Supplemental finite computational source-fidelity review; not a Lean verdict",
        "session": "sess-20261211-2011-da78",
        "reproduction_command": "python e64-model-review/review_models.py",
        "review_code_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "registered_target": REGISTERED_TARGET,
        "source": {
            "path": "reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.lean",
            "supplied_upstream_pin": "cf132ca7359511e05abdd684e74c885cb2feacce",
            "retrieval": "Exact cached Git blob, with byte hash checked before parsing",
            "git_blob": git_blob(data),
            "bytes": len(data),
            "sha256": sha256(data).hexdigest(),
            "H2_extracted_body_sha256": sha256(h2.encode()).hexdigest(),
        },
        "literal_interpretation": "R_t(x,z) iff z=x or z=b_t[x] or z=c_t[x]; t ranges over 0,1,2",
        "premise_check_method": "Exact degree counts; intersections of incident-column sets and the statement's linked-neighbor sets for all distinct point pairs; all 105 normalization equivalences.",
        "source_fidelity_conclusion": "All three exact literal models admit explicit row/column permutations satisfying all five registered H2 premises. The normalized matrices also satisfy the literal H2 conclusion via inverse permutations and flip=false. No vacuity or orientation mismatch found.",
        "models": records,
        "limitations": [
            "This computation gives concrete nonvacuity witnesses, not the universal classification theorem.",
            "Python execution is supplemental evidence and does not replace the stock Lean kernel acceptance.",
            "No assertion about isomorphism/nonisomorphism between the three models or global graph minimality is made.",
            "Original unnormalized model labels need not satisfy the first-three-columns premise; the explicit renaming does.",
        ],
    }
    args.output.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"output": str(args.output), "source_sha256": output["source"]["sha256"], "all_models_satisfy_all_H2_premises_after_explicit_renaming": True, "graphs": [{"t": r["model_index_t"], "girth": r["incidence_graph"]["girth"], "diameter": r["incidence_graph"]["diameter"], "first_columns": r["normalization"]["first_three_original_columns"]} for r in records]}))


if __name__ == "__main__":
    main()
