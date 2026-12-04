#!/usr/bin/env python3
"""Check only the focused source repair and saved failure evidence; never run Lean."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re


OLD_SHA = "d3f53d4f4e2f24434d4e2915e1fb2715b2ff50282f722afc13472d12641cd41c"
NEW_SHA = "5e30ba167a36dd86e81c455f6cc14ed9be5ea6e43827106c3f451bfc81cbca2d"
RECEIPT_SHA = "140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e"
OLD_ANCHOR = """  deriving DecidableEq, Fintype

def allSymmetries : List D4 :=
  [.identity, .rot90, .rot180, .rot270, .reflectRows,
   .reflectColumns, .transpose, .antiTranspose]
"""
NEW_ANCHOR = """  deriving DecidableEq

def allSymmetries : List D4 :=
  [.identity, .rot90, .rot180, .rot270, .reflectRows,
   .reflectColumns, .transpose, .antiTranspose]

/-- Explicit computable enumeration avoids the derived completeness rewrite. -/
instance : Fintype D4 where
  elems := allSymmetries.toFinset
  complete := by
    intro g
    apply List.mem_toFinset.mpr
    cases g <;> simp [allSymmetries]
"""


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest(folder):
    manifest = json.loads((folder / "MANIFEST.json").read_text())
    rows = manifest["files"]
    expected = {row["path"] for row in rows}
    assert len(expected) == len(rows)
    for row in rows:
        relative = Path(row["path"])
        assert not relative.is_absolute() and ".." not in relative.parts
        path = folder / relative
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == row["bytes"] and sha(path) == row["sha256"]
    actual = {p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()}
    assert actual == expected | {"MANIFEST.json"}
    return {"sha256": sha(folder / "MANIFEST.json"), "bound_files": len(rows),
            "bound_bytes": sum(row["bytes"] for row in rows)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    packet = args.packet.resolve()
    workspace = packet.parent
    original = workspace / "c3333-budget-normalization-review"
    old_path = original / "BudgetNormalization35Review.lean"
    new_path = packet / "BudgetNormalization35Review.lean"
    old, new = old_path.read_text(), new_path.read_text()
    assert sha(old_path) == OLD_SHA and sha(new_path) == NEW_SHA
    assert old.count(OLD_ANCHOR) == 1
    assert new == old.replace(OLD_ANCHOR, NEW_ANCHOR)
    names = ["Packing35.BudgetNormalization." + name
             for name in re.findall(r"^theorem (\w+)", new, re.M)]
    inventory = json.loads((packet / "declaration-inventory.json").read_text())
    old_inventory = json.loads((original / "declaration-inventory.json").read_text())
    assert names == inventory["theorems"] == old_inventory["theorems"]
    assert len(names) == inventory["theorem_count"] == 42
    assert re.findall(r"^#print axioms (\S+)", new, re.M) == names
    assert inventory["source_sha256"] == NEW_SHA
    assert re.findall(r"^import (\S+)", new, re.M) == ["Mathlib"]
    assert "deriving DecidableEq, Fintype" not in new
    assert new.count("instance : Fintype D4 where") == 1

    receipt_path = packet / "reference/bridge-v2-research-helper-receipt.json"
    assert sha(receipt_path) == RECEIPT_SHA
    receipt = json.loads(receipt_path.read_text())
    assert receipt["helper_check_passed"] is False
    rows = receipt["compile_ledger"]["modules"]
    row = next(r for r in rows if r["module"] == "BudgetNormalization35Review")
    dependent = next(r for r in rows if r["module"] == "PhysicalBudgetNormalization35Review")
    assert row["source_sha256"] == OLD_SHA and row["exit_code"] == 1
    assert row["kernel_compile_success"] is False and len(row["compiler_errors"]) == 1
    error = row["compiler_errors"][0]
    assert error["pos"]["line"] == 34 and "D4.enumList_nodup" in error["data"]
    diagnostic = json.loads((packet / "compiler-diagnostic.json").read_text())
    assert diagnostic["budget_module"] == row and diagnostic["physical_budget_module"] == dependent
    assert dependent["scheduler_action"] == "skip" and dependent["kernel_compile_success"] is False
    assert set(dependent["blocked_by"]) == {"BudgetNormalization35Review", "PhysicalSymmetry35Review"}

    provenance = json.loads((packet / "source-provenance.json").read_text())
    assert provenance["source_sha256"] == NEW_SHA and provenance["new_lean_uncompiled"] is True
    assert provenance["generated_fintype_instance_implementation_changed"] is True
    for saved in provenance["protected_workspace_inputs"]:
        path = workspace / saved["path"]
        assert path.stat().st_size == saved["bytes"] and sha(path) == saved["sha256"]
    assert (packet / "reference/prior-MANIFEST.json").read_bytes() == (original / "MANIFEST.json").read_bytes()
    prior_manifest = check_manifest(original)
    physical_source = workspace / "c3333-physical-budget-normalization-review/PhysicalBudgetNormalization35Review.lean"
    assert not re.search(r"deriving[^\n]*Fintype|\benumList\b", physical_source.read_text())
    manifest = check_manifest(packet) if args.check_manifest else None
    result = {
        "status": "FOCUSED_FINTYPE_SOURCE_REPAIR_STATIC_CHECK_PASSED_UNCOMPILED",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "source_sha256": NEW_SHA, "source_bytes": new_path.stat().st_size,
        "exact_single_anchor_replacement": True,
        "original_explicit_definitions_theorem_statements_bodies_and_tables_unchanged": True,
        "generated_fintype_instance_implementation_changed": True,
        "theorem_count": 42, "actual_failed_receipt_sha256": RECEIPT_SHA,
        "actual_failed_source_compile_seconds": row["elapsed_seconds"],
        "physical_budget_source_unchanged": True,
        "prior_manifest": prior_manifest, "manifest_checked": manifest,
        "kernel_checked": False, "lean_executed_for_this_repair": False,
        "network_requests": 0, "sat_searches": 0, "shared_state_changes": False,
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "scope": "Exact repair identity and real failure provenance only; no Lean acceptance or repeated finite enumeration audit."
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
