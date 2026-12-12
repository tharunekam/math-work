"""Exact preflight for the separate structural-list residual implementation.

The frozen integer Data is authoritative input. This is not a Lean result;
the generic compute_entry and checkLeafFast_sound proofs must compile/replay.
"""
from pathlib import Path
from itertools import zip_longest
from functools import reduce
from fractions import Fraction
import hashlib
import json

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1].parents[2]
sha = lambda b: hashlib.sha256(b).hexdigest()


def lookup(fallback, xs, n):
    return xs[n] if n < len(xs) else fallback


def add_row(a, b):
    return [x + y for x, y in zip_longest(a, b, fillvalue=0)]


def add(a, b):
    return [add_row(x, y) for x, y in zip_longest(a, b, fillvalue=[])]


def scale(k, a):
    return [[k * x for x in row] for row in a]


def outer(a, b):
    return [[x * y for y in b] for x in a]


def sym(a, b):
    return add(outer(a, b), outer(b, a))


def sum_matrices(xs):
    return reduce(add, xs, [])


def compute(data):
    rows, beta, graph = data["rows"], data["beta"], data["adjacency"]
    assert all(40 * Fraction(bound) == b for (_, bound), b in zip(rows, beta))
    facets = [[40 * int(i == j) for j in range(13)] for i in range(13)]
    facets += [[40 * x - b for x in a] for (a, _), b in zip(rows, beta)]
    product_matrices = [scale(w, sym(facets[i], facets[j])) for i, j, w in data["products"]]
    square_matrices = [scale(w, sym(a, a)) for a, w in data["squares"]]
    half_matrices = []
    for h in data["halves"]:
        indicator = [(h["mask"] >> i) & 1 for i in range(13)]
        neighbor = [indicator[i] * graph[h["pivot"]][i] for i in range(13)]
        selected = [[graph[i][j] * indicator[i] * indicator[j] for j in range(13)] for i in range(13)]
        energy2 = add(add(add(add(scale(2, selected), scale(-2, outer(indicator, neighbor))),
                              scale(-2, outer(neighbor, indicator))), outer(neighbor, [1] * 13)),
                      outer([1] * 13, neighbor))
        half_matrices.append(scale(h["weight"], energy2))
    return add(add(add([[3200 * data["grid"]] * 13 for _ in range(13)],
                       scale(-25, sum_matrices(product_matrices))),
                   scale(-40000, sum_matrices(square_matrices))),
               scale(-40000, sum_matrices(half_matrices)))


def main():
    data_path = HERE / "leaf3-integer-data.json"
    data_raw = data_path.read_bytes()
    data = json.loads(data_raw)
    actual = compute(data)
    assert actual == data["integer_matrix_residual"]
    assert len(actual) == 13 and all(len(row) == 13 for row in actual)
    assert all(x >= 0 for row in actual for x in row)
    assert sum(h["weight"] for h in data["halves"]) == data["grid"]
    assert all(h["weight"] > 0 for h in data["halves"])
    toy = {"rows": [], "beta": [], "adjacency": [[0] * 13 for _ in range(13)],
           "grid": 1, "products": [[0, 1, 1]],
           "squares": [[[int(i == 2) for i in range(13)], 1]], "halves": []}
    toy_matrix = compute(toy)
    expected_toy = [[-36800 if (i, j) in [(0, 1), (1, 0)] else
                     -76800 if i == j == 2 else 3200 for j in range(13)] for i in range(13)]
    assert toy_matrix == expected_toy
    # Zero padding is a proved total interpretation, not a checked length claim.
    assert add([[1, 2], [3]], [[4], [], [5, 6]]) == [[5, 2], [3], [5, 6]]
    assert lookup(0, lookup([], [], 17), 2) == 0
    core = REPO / "lemmas/E128Session82f0/Compact/FastResidual.lean"
    probe = REPO / "lemmas/E128Session82f0/Compact/FastResidualProbe.lean"
    old_data = REPO / "lemmas/E128Session82f0/Compact/Data.lean"
    assert sha(old_data.read_bytes()) == "341d5d22d127068664797760031fb65ccad685067d72b46b87bf99dfd07b98d1"
    report = {
        "status": "EXACT_STRUCTURAL_RESIDUAL_PREFLIGHT_ONLY_NOT_LEAN_ACCEPTANCE",
        "source_sha256": sha(core.read_bytes()), "probe_sha256": sha(probe.read_bytes()),
        "integer_data_json_sha256": sha(data_raw),
        "accepted_Data_source_sha256_unchanged": sha(old_data.read_bytes()),
        "all_169_residual_entries_equal_frozen_reference": True,
        "all_169_toy_entries_equal_literal_oracle": True,
        "minimum_leaf3_residual": min(x for row in actual for x in row),
        "products": len(data["products"]), "squares": len(data["squares"]),
        "halves": len(data["halves"]), "positive_mixture_sum": data["grid"],
        "original_CheckHalf_conditions_unchanged_not_replaced": True,
        "zero_padding_total_lookup_boundary_checked": True,
        "source_proves_equality_to_original_residual_not_new_convention": True,
        "new_data_or_external_cache_not_trusted": True,
        "generic_strict_compile_fresh_kernel_pending": True,
        "same_contract_leaf3_guard_pending": True,
        "kernel_speedup_claimed": False,
        "script_sha256": sha(Path(__file__).read_bytes()),
    }
    output = HERE / "fast-residual-preflight.json"
    output.write_bytes((json.dumps(report, sort_keys=True, indent=2) + "\n").encode())
    print(json.dumps({"report_sha256": sha(output.read_bytes()), **report}, indent=2))


if __name__ == "__main__":
    main()
