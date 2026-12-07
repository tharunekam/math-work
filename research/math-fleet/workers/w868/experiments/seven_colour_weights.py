"""Verify a weighted-colouring certificate for every seven-vertex core at 28 edges.

The checker uses integer arithmetic and the positive graph catalogue from
seven_catalogue.py. No optimisation solver or dynamic set-cover table is used.
"""
import argparse
from itertools import combinations
import gzip
import hashlib
import json
from pathlib import Path

from seven_catalogue import check


def verify(catalogue, records):
    check(catalogue)
    hard = {core for core, witness in zip(catalogue["levels"][7], catalogue["witnesses"])
            if "family" in witness}
    assert len(records) == len(hard) == 18 and {r["core"] for r in records} == hard
    rows_checked = subsets_checked = entries_checked = 0
    for record in records:
        core = record["core"]
        edges = {(x, y) for y in range(7) for x in range(y)
                 if core >> (y * (y - 1) // 2 + x) & 1}
        budget = 28 - len(edges)
        triangles = [set(vs) for vs in combinations(range(7), 3)
                     if set(combinations(vs, 2)) <= edges]
        sizes = set()
        for row in record["rows"]:
            low, high = row["count"]
            scale, offset = row["edge_weight"], row["per_attachment"]
            assert 1 <= low <= high <= budget // 4 and min(scale, offset) >= 0
            sizes.update(range(low, high + 1))
            weights = []
            for code, weight in row["colour_weights"]:
                assert 0 <= code < 4 ** 7 and weight > 0
                colours = tuple(code // (4 ** v) % 4 for v in range(7))
                assert all(colours[x] != colours[y] for x, y in edges)
                weights.append((colours, weight))
            assert sum(w for _, w in weights) > scale * budget + offset * high
            entries_checked += len(weights)
            for mask in range(128):
                S = {v for v in range(7) if mask & (1 << v)}
                if not 4 <= len(S) <= budget - 4 * (low - 1) or any(t <= S for t in triangles):
                    continue
                blocked = sum(w for c, w in weights if len({c[v] for v in S}) == 4)
                assert blocked <= scale * len(S) + offset
                subsets_checked += 1
            rows_checked += 1
        assert sizes == set(range(1, budget // 4 + 1))
    return {"cores": len(hard), "weight_rows": rows_checked, "colour_entries": entries_checked,
            "admissible_subset_checks": subsets_checked}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve().parent
    parser.add_argument("--catalogue", type=Path, default=here / "seven-colouring-family.json.gz")
    parser.add_argument("--weights", type=Path, default=here / "seven-colour-weights.json")
    args = parser.parse_args()
    with gzip.open(args.catalogue, "rt") as f:
        catalogue = json.load(f)
    data = args.weights.read_bytes()
    receipt = verify(catalogue, json.loads(data))
    receipt["weights_sha256"] = hashlib.sha256(data).hexdigest()
    print(json.dumps(receipt, sort_keys=True))
