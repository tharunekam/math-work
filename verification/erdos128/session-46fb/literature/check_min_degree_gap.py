"""Own exact finite diagnostic for the literature's minimum-degree hypothesis.

Session sess-20261214-0605-46fb. Does not execute fetched source or claim a
Lean proof. In particular, the witness is NOT a counterexample to D2.
"""
from collections import Counter
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


BASE = Path(__file__).resolve().parents[1]
GRAPH_PATH = BASE / "diagnostics/d2-graph-automorphisms.json"
SOURCE_PATH = BASE / "inputs/verify.py"
SOURCE_SHA256 = "28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667"


def main():
    assert hashlib.sha256(SOURCE_PATH.read_bytes()).hexdigest() == SOURCE_SHA256
    raw = GRAPH_PATH.read_bytes()
    saved = json.loads(raw)
    vertices = tuple(range(13)) + (14,)
    assert tuple(saved["vertices"]) == vertices
    assert saved["source_graph_sha256"] == SOURCE_SHA256
    actual = {tuple(e) for e in saved["edges"]}

    # Independently express the paper's index-three graph in original labels.
    colors = (tuple(range(3)), tuple(range(3, 6)), (6, 7))
    x_cycle, y_cycle = (8, 12, 10), (11, 9, 13)
    expected = set()

    def edge(a, b):
        expected.add(tuple(sorted((a, b))))

    for j in range(3):
        for k in range(3):
            if j <= k:
                edge(j, 3 + k)
    for k in range(3):
        for ell in range(2):
            if k <= ell:
                edge(3 + k, 6 + ell)
    for ell in range(2):
        for j in range(3):
            if ell < j:
                edge(6 + ell, j)
    for color in range(3):
        for v in colors[color]:
            edge(v, x_cycle[color])
            edge(v, y_cycle[color])
        for other in range(3):
            if color != other:
                edge(x_cycle[color], y_cycle[other])
        edge(14, x_cycle[color])
        edge(15, y_cycle[color])
    edge(14, 15)
    expected = {e for e in expected if set(e) <= set(vertices)}
    assert actual == expected and len(actual) == 33

    edge_masks = [(1 << vertices.index(a)) | (1 << vertices.index(b))
                  for a, b in sorted(actual)]
    independent = [m for m in range(1 << len(vertices))
                   if all(m & e != e for e in edge_masks)]
    alpha = max(m.bit_count() for m in independent)
    degrees = Counter(v for e in actual for v in e)
    minimum = min(degrees[v] for v in vertices)
    assert alpha == 5 and minimum == 3
    assert F(alpha, 14) <= F(2, 5)
    assert F(8, 14) > F(1, 2)
    assert F(minimum, 14) < F(1, 3)

    # A half for this one weighting illustrates that this is only a scope gap.
    half_vertices = (0, 1, 2, 9, 10, 12, 14)
    half_edges = [e for e in sorted(actual) if set(e) <= set(half_vertices)]
    energy = F(2 * len(half_edges), 14 * 14)
    assert len(half_vertices) == 7 and energy <= F(1, 25)
    report = {
        "session_id": "sess-20261214-0605-46fb",
        "status": "exact_finite_scope_gap_diagnostic_not_a_Lean_receipt",
        "registered_root_proved": False,
        "D2_donor_proved": False,
        "source_graph_commit": "cab699ae1168696a0bef6ff3be234429737df6b2",
        "source_graph_sha256": SOURCE_SHA256,
        "saved_graph_sha256": hashlib.sha256(raw).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "paper": "https://arxiv.org/html/2612.17292v1",
        "paper_hypothesis_tested": "Theorem 1.2: minimum degree greater than n/3",
        "graph_mapping": {
            "r0": 0, "r1": 1, "r2": 2, "b0": 3, "b1": 4,
            "b2": 5, "g0": 6, "g1": 7, "x_r": 8, "y_r": 11,
            "x_b": 12, "y_b": 9, "x_g": 10, "y_g": 13,
            "x": 14, "y": 15,
        },
        "deleted_paper_labels": ["y_g", "y"],
        "vertices": vertices,
        "uniform_weight": "1/14",
        "independence_number": alpha,
        "independent_mass_maximum": str(F(alpha, 14)),
        "heavy_mass": str(F(8, 14)),
        "minimum_degree_vertices": [v for v in vertices if degrees[v] == minimum],
        "minimum_neighbor_mass": str(F(minimum, 14)),
        "D2_input_constraints_satisfied": True,
        "paper_minimum_degree_condition_satisfied": False,
        "not_a_counterexample_to_D2": True,
        "example_half_vertices": half_vertices,
        "example_half_edges": half_edges,
        "example_half_ordered_energy": str(energy),
    }
    target = Path(__file__).with_name("minimum-degree-gap.json")
    target.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"output": str(target), "sha256": hashlib.sha256(target.read_bytes()).hexdigest(),
                      "independent_mass": str(F(alpha, 14)), "heavy_mass": str(F(8, 14)),
                      "minimum_neighbor_mass": str(F(minimum, 14)), "example_half_energy": str(energy)}))


if __name__ == "__main__":
    main()
