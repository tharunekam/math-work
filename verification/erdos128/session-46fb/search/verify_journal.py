"""Audit partial D2 cells without asserting a covering or a Lean proof.

Session sess-20261214-0605-46fb. Uses the immutable original exact polynomial
and dual computations, and independently reconstructs each cell's ancestry.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse
import json
import runpy
import sys

cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("journal", type=Path)
cli.add_argument("--report", type=Path, required=True)
cli.add_argument("--search-source", choices=["d2_search.py", "d2_search_v2.py"],
                 default="d2_search.py")
args = cli.parse_args()
root = Path(__file__).resolve().parents[1]
records = [json.loads(line) for line in args.journal.read_text().splitlines() if line]
header = records[0]["header"]
require = lambda condition, message: None if condition else (_ for _ in ()).throw(ValueError(message))
require(header["source_sha256"] == sha256((root / "search" / args.search_source).read_bytes()).hexdigest(),
        "search source mismatch")
require(header["orders"] in ([], [[0, 5]]), "unapproved orientation restriction")
original = root / "inputs/verify_rlt.py"
input_manifest = json.loads((root / "inputs/manifest.json").read_text())
original_sha = next(item["sha256"] for item in input_manifest["files"]
                    if item["local_name"] == "verify_rlt.py")
require(sha256(original.read_bytes()).hexdigest() ==
        original_sha,
        "immutable verifier mismatch")
old_argv = sys.argv[:]
sys.argv = [str(original), "--certificate", str(args.journal), "--mask", "24575",
            "--heavy", "0,1,2,3,4,5,6,7", "--alpha", "2/5"]
for i, j in header["orders"]:
    sys.argv += ["--order", f"{i},{j}"]
sys.path.insert(0, str(original.parent))
v = runpy.run_path(str(original), run_name="original_exact_verifier")
sys.argv = old_argv
require(header["vertices"] == list(v["LABELS"]), "graph labels mismatch")
require(header["edges"] == sorted(map(list, v["EDGES"])), "graph edges mismatch")
require(header["heavy"] == list(range(8)) and F(header["alpha"]) == F(2, 5), "domain mismatch")
n = v["N"]
identity = v["IDENTITY"]
rows = []
for mask in range(1 << n):
    row = v["mask_row"](mask)
    if v["ind"](row) and all(row[i] or not v["ind"](v["add"](row, identity[i])) for i in range(n)):
        rows.append((tuple(-x for x in row), F(-2, 5)))
rows.append((tuple(int(i in range(8)) for i in v["LABELS"]), F(1, 2)))
for i, j in header["orders"]:
    rows.append((tuple(int(k == i) - int(k == j) for k in v["LABELS"]), F(0)))

nodes = {}
for record in records[1:]:
    require(record["path"] not in nodes, "duplicate journal node")
    nodes[record["path"]] = record

def expected_rows(path):
    out = list(rows)
    for k, side in enumerate(path):
        parent = nodes[path[:k]]["node"]
        require(parent[0] == "b" and side in "01", "invalid parent")
        a, b = tuple(parent[1]), F(parent[2])
        out.append((a, b) if side == "0" else (tuple(-x for x in a), -b))
    return out

def check_leaf(cell_rows, proof):
    terms, halves = proof
    normals = list(identity) + [tuple(F(x) - b for x in a) for a, b in cell_rows]
    remain = [F(x, 25) for x in v["product"](v["ONES"], v["ONES"])]
    for i, j, weight in terms:
        q = F(weight)
        require(0 <= i <= j < len(normals) and q >= 0, "invalid product")
        remain = [x - q*y for x, y in zip(remain, v["product"](normals[i], normals[j]))]
    total = F(0)
    for mask, p, weight, lower, upper in halves:
        q = F(weight)
        require(q > 0 and 0 <= mask < (1 << n) and 0 <= p < n and not (mask >> p & 1),
                "invalid half")
        row = v["mask_row"](mask)
        require(v["derive"](cell_rows, tuple(-x for x in row), lower) >= -F(1, 2),
                "negative pivot mass")
        require(v["derive"](cell_rows, v["add"](row, identity[p]), upper) >= F(1, 2),
                "pivot over capacity")
        remain = [x - q*y for x, y in zip(remain, v["witness_energy"](mask, p))]
        total += q
    require(total == 1 and all(x >= 0 for x in remain), "quadratic certificate failure")
    return {"products": len(terms), "halves": len(halves),
            "positive_residuals": sum(x > 0 for x in remain)}

leaves = []
frontier = []
for path, record in nodes.items():
    actual = [(tuple(a), F(b)) for a, b in record["bounds"]]
    require(actual == expected_rows(path), "cell ancestry mismatch: " + path)
    node = record["node"]
    if node[0] == "r":
        require(len(node) == 2, "invalid leaf syntax")
        leaves.append({"path": path, **check_leaf(actual, node[1])})
    else:
        require(node[0] == "b" and len(node) == 3 and len(node[1]) == n and
                all(isinstance(x, int) for x in node[1]), "invalid split")
        F(node[2])
        for side in "01":
            if path + side not in nodes:
                frontier.append(path + side)

report = {
    "session_id": "sess-20261214-0605-46fb",
    "journal_sha256": sha256(args.journal.read_bytes()).hexdigest(),
    "original_verifier_sha256": sha256(original.read_bytes()).hexdigest(),
    "auditor_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    "header": header, "nodes": len(nodes), "closed_cells": len(leaves),
    "open_frontier": frontier, "cell_audits": leaves,
    "coverage_complete": not frontier, "lean_acceptance": False,
    "scope": "Exact rational conditional cells only; no full donor or registered target acceptance."
}
args.report.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({k: report[k] for k in ["journal_sha256", "nodes", "closed_cells", "open_frontier",
                                      "coverage_complete", "lean_acceptance"]}, indent=2))
