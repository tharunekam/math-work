"""Bounded, untrusted comparison of two independently specified path bounds.

This does not establish a Lean theorem or a full-case certificate. The input
subtrees and all source hashes are retained so the arithmetic can be replayed.
"""
from pathlib import Path
import hashlib
import json
import time

from durable_sharp_v4_zero import Model
from sharp_model_base import LimitReached
from window_comparison import load

BASE = Path(__file__).resolve().parent


def main():
    arith = (BASE / "SevenArith.snapshot.lean").read_text()
    report = {
        "scope": "Twelve disjoint completed subtrees; ordinary arithmetic prototype only",
        "lean_verified": False,
        "sources": {name: hashlib.sha256((BASE / name).read_bytes()).hexdigest()
                    for name in ("durable_sharp_v4_zero.py", "sharp_model_base.py",
                                 "SevenArith.snapshot.lean", "window_comparison.py")},
        "cases": [],
    }
    for mode in ("five", "seventeen", "fermat257"):
        for record, X in load(mode):
            row = {"mode": mode, "old_id": record["id"], "X": X,
                   "N": record["N"], "old_nodes": record["subtree_nodes"], "runs": []}
            for zero, tail in ((False, False), (True, False), (False, True), (True, True)):
                model = Model(mode, arith, 2**21, 7, 16, 8, False, True, zero, tail)
                model.cap = 2000
                row["initial_three_budget"] = model.params(X)[3]
                started = time.monotonic()
                try:
                    model.visit(X, record["N"])
                    status = "complete_unverified"
                except LimitReached as exc:
                    status = str(exc)
                row["runs"].append({"zero_mod5": zero, "mersenne_odd_tail": tail,
                                    "nodes": model.nodes,
                                    "seconds": time.monotonic() - started, "status": status})
            report["cases"].append(row)
            (BASE / "zero_mod5_comparison.json").write_text(json.dumps(report, indent=2) + "\n")
            print(json.dumps({k: v for k, v in row.items() if k != "X"}), flush=True)
    report["total_nodes_by_configuration"] = [sum(c["runs"][i]["nodes"] for c in report["cases"])
                                               for i in range(4)]
    (BASE / "zero_mod5_comparison.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
