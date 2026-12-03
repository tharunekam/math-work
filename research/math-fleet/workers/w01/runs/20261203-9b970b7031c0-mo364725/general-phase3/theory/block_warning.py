"""Generate and verify the specific 3,5,11 bridge warning as an integer matrix."""
from collections import Counter
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]
determinant = runpy.run_path(str(ROOT / "theory/primitive-sparse/verify.py"))["determinant"]
edges = [(0, 1, 1, 1), (1, 2, 1, 1), (2, 0, 1, 1)]
marks = []
size = 3
for center, mass in enumerate((3, 5, 11)):
    last = center
    for step in range(2 * mass - 1):
        nxt = size
        size += 1
        edges.append((last, nxt, 1, -1))
        if step % 2 == 0:
            marks.append(nxt)
        last = nxt
rows = []
for x, y, u, v in edges:
    row = [0] * size
    row[x], row[y] = u, v
    rows.append(row)
rows.append([int(i in marks) for i in range(size)])
assert len(rows) == size + 1
minors = [determinant(rows[:i] + rows[i + 1:]) for i in range(size + 1)]
assert sorted(abs(n) for n in minors[:3]) == [3, 9, 13]
assert all(x % 2 == 0 for x in minors[3:])
assert gcd(*minors) == 1 and all(abs(x) != 1 for x in minors)
supports = [{i for i, row in enumerate(rows) if row[j]} for j in range(size)]
assert max(map(len, supports)) <= 4
assert max(len(u & v) for u, v in combinations(supports, 2)) <= 1
certificate = {
    "scope": "An abstract signed incidence matrix, not a simplicial counterexample",
    "rows_columns": [len(rows), size],
    "ordinary_rows_vertex_vertex_sign_sign": edges,
    "final_row_positive_vertex_marks": marks,
    "effective_weights": [3, 5, 11],
    "integer_maximal_minors_in_omitted_row_order": minors,
    "abs_histogram": dict(sorted(Counter(map(abs, minors)).items())),
    "maximal_minor_gcd": gcd(*minors),
    "pairwise_column_common_rows_max": max(len(u & v) for u, v in combinations(supports, 2)),
    "column_weight_max": max(map(len, supports)),
    "actual_absolute_chain_obstruction": "The only branching row is a single triangle or higher simplex. The mod-two boundary of all top faces on this unanchored component would have to be a cycle supported on that one face. The ordinary simplicial boundary of one positive-dimensional face is nonzero.",
    "relative_chain_obstruction": "With just one relative branch face, its mod-two cycle condition forces every ridge of that face into L. Then it is itself an integral relative cycle, while the nonorientable component contributes no integral top cycle on the branch pair. This contradicts the isomorphism for an acyclic deletion/link pair.",
}
destination = Path(__file__).with_name("block-warning.json")
destination.write_text(json.dumps(certificate, indent=2) + "\n")
print(json.dumps({k: certificate[k] for k in ("rows_columns", "abs_histogram", "maximal_minor_gcd", "pairwise_column_common_rows_max", "column_weight_max")}))
