#!/usr/bin/env python3
"""Cross-check and freeze the reproducible four-case external certificate packet."""
from pathlib import Path
import hashlib
import json

out = Path(__file__).resolve().parent
root = out.parent
packed = json.loads((out / "certificates/MANIFEST.json").read_text())
tree = json.loads((root / "sat/split-tree/TREE.complete.json").read_text())
records = []
for case in range(1, 5):
    replay = json.loads((root / f"sat/dpll-probes/h{case}-verification.json").read_text())
    report = packed["cases"][case - 1]
    node = tree["nodes"][tree["roots"][case - 1]]
    assert replay["independent_replay"] == "PASS"
    assert replay["cnf_sha256"] == report["input_cnf_sha256"] == node["cnf_sha256"]
    assert replay["tree_sha256"] == report["signed_tree_sha256"]
    assert replay["branches"] == report["decisions"]
    assert replay["conflict_leaves"] == report["conflict_leaves"]
    assert report["normalization_equivalence"] == report["lean_decoder_roundtrip"] == "PASS"
    records.append({"canonical_case": case, "case_units": node["units"],
                    "independent_replay": "PASS", "decisions": report["decisions"],
                    "leaves": report["conflict_leaves"], "depth": report["maximum_depth"],
                    "payload_bytes": report["payload_bytes"], "cnf_sha256": replay["cnf_sha256"],
                    "signed_tree_sha256": replay["tree_sha256"],
                    "payload_sha256": report["payload_sha256"]})

paths = [out / "DPLL.lean", out / "pack_certificates.py", Path(__file__),
         out / "certificates/MANIFEST.json", root / "sat/dpll_probe.cpp", root / "sat/verify_dpll.cpp"]
for case in range(1, 5):
    paths.extend([root / f"sat/canonical-cases/h{case}.cnf",
                  root / f"sat/dpll-probes/h{case}-verification.json",
                  root / "sat/dpll-probes" / (f"h{case}-long.tree" if case < 4 else "h4.tree")])
    for suffix in [".positive.tree", ".chunks.txt", ".manifest.json"]:
        paths.append(out / f"certificates/h{case}{suffix}")
files = [{"path": str(path.relative_to(root)), "bytes": path.stat().st_size,
          "sha256": hashlib.sha256(path.read_bytes()).hexdigest()} for path in paths]
report = {"target": tree["target"], "status": "FOUR_CANONICAL_CASES_COMPLETE_EXTERNALLY_VERIFIED_DPLL",
          "formal_lean_verification": "PENDING",
          "original_canonical_reduction_blob": "0a1eb95c8345bb88db74ed2af57fcae7a948bf49",
          "case_coverage": "(A ∧ B) ∨ (A ∧ ¬B) ∨ (¬A ∧ C) ∨ (¬A ∧ ¬C)",
          "checks": {"all_original_branch_trees": "PASS_INDEPENDENT_OCCURRENCE_COUNTER_REPLAY",
                     "root_input_formulas_match_canonical_units": "PASS",
                     "positive_branch_normalization": "PASS_RECURSIVE_EQUIVALENCE",
                     "packed_Lean_decoder_roundtrip": "PASS", "case_partition": "PASS"},
          "cases": records, "files": files}
manifest = out / "EXTERNAL_COMPLETE_MANIFEST.json"
manifest.write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"status": report["status"],
                  "manifest_sha256": hashlib.sha256(manifest.read_bytes()).hexdigest(),
                  "case_count": len(records),
                  "maximum_payload_bytes": max(row["payload_bytes"] for row in records),
                  "artifact_bytes": sum(row["bytes"] for row in files)}, indent=2))
