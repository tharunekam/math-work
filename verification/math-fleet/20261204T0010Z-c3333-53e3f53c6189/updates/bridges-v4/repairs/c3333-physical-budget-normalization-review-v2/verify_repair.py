#!/usr/bin/env python3
"""Check the exact three proof repairs and genuine failure binding; never run Lean."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import difflib
import hashlib
import json
from pathlib import Path
import re


MODULE = "PhysicalBudgetNormalization35Review"
OLD_PACKET = "c3333-physical-budget-normalization-review"
NEW_PACKET = OLD_PACKET + "-v2"
OLD_SHA = "f3187f21f4513d4867f855c73c9444dbe0e0d12f3e872c69ea5e87227b1ca4f1"
NEW_SHA = "c8fd6b1893ab6d9d58f0e78b1d88a58e5bb116617fc6763cb5a09afe26a2a048"
RECEIPT_SHA = "5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2"
REPAIRS = [
    (
        "  | rot180 => exact preserves_comp _ _ hRT hRT\n",
        """  | rot180 =>
      change Preserves (fun F =>
        reflectFamily (transposeFamily (reflectFamily (transposeFamily F))))
      exact preserves_comp
        (fun F => reflectFamily (transposeFamily F))
        (fun F => reflectFamily (transposeFamily F)) hRT hRT
""",
    ),
    (
        "  | reflectColumns => exact preserves_comp _ _ transposeFamily_preserves hRT\n",
        """  | reflectColumns =>
      change Preserves (fun F => transposeFamily (reflectFamily (transposeFamily F)))
      exact preserves_comp transposeFamily
        (fun F => reflectFamily (transposeFamily F)) transposeFamily_preserves hRT
""",
    ),
    (
        "  | antiTranspose => exact preserves_comp _ _ reflectFamily_preserves hTR\n",
        """  | antiTranspose =>
      change Preserves (fun F => reflectFamily (transposeFamily (reflectFamily F)))
      exact preserves_comp reflectFamily
        (fun F => transposeFamily (reflectFamily F)) reflectFamily_preserves hTR
""",
    ),
]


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
    original = workspace / OLD_PACKET
    old_path, new_path = original / (MODULE + ".lean"), packet / (MODULE + ".lean")
    old, new = old_path.read_text(), new_path.read_text()
    assert sha(old_path) == OLD_SHA and sha(new_path) == NEW_SHA
    expected = old
    for before, after in REPAIRS:
        assert expected.count(before) == 1
        expected = expected.replace(before, after)
    assert new == expected
    expected_diff = "".join(difflib.unified_diff(
        old.splitlines(keepends=True), new.splitlines(keepends=True),
        fromfile=OLD_PACKET + "/" + MODULE + ".lean",
        tofile=NEW_PACKET + "/" + MODULE + ".lean"))
    assert (packet / "source.diff").read_text() == expected_diff
    headers = lambda s: re.findall(r"^theorem\s+.*?:=", s, re.M | re.S)
    assert headers(old) == headers(new)
    names = ["Packing35.PhysicalBudgetNormalizationReview." + name
             for name in re.findall(r"^theorem (\w+)", new, re.M)]
    inventory = json.loads((packet / "declaration-inventory.json").read_text())
    old_inventory = json.loads((original / "declaration-inventory.json").read_text())
    assert names == inventory["theorems"] == old_inventory["theorems"]
    assert len(names) == inventory["theorem_count"] == 16
    assert re.findall(r"^#print axioms (\S+)", new, re.M) == names
    assert inventory["source_sha256"] == NEW_SHA and inventory["kernel_checked"] is False
    assert re.findall(r"^import (\S+)", new, re.M) == [
        "BudgetNormalization35Review", "PhysicalSymmetry35Review"]

    receipt_path = packet / "reference/bridge-v3-research-helper-receipt.json"
    assert sha(receipt_path) == RECEIPT_SHA
    live_receipt = workspace / "bridge-observations/47259166210/recovered/research-helper-receipt.json"
    assert receipt_path.read_bytes() == live_receipt.read_bytes()
    receipt = json.loads(receipt_path.read_text())
    assert receipt["helper_check_passed"] is False
    assert receipt["observed_axiom_report_count"] == len(receipt["axioms"]) == 149
    rows = {r["module"]: r for r in receipt["compile_ledger"]["modules"]}
    row = rows[MODULE]
    assert row["source_sha256"] == OLD_SHA and row["exit_code"] == 1
    assert row["kernel_compile_success"] is False and row["stopped_for"] is None
    errors = row["compiler_errors"]
    assert [e["pos"]["line"] for e in errors] == [79, 82, 84]
    for error, constructor in zip(errors, ["rot180", "reflectColumns", "antiTranspose"]):
        assert "Application type mismatch" in error["data"]
        assert "preserves_comp (transform BudgetNormalization.D4." + constructor in error["data"]
        assert "(fun F => F)" in error["data"]
    diagnostic = json.loads((packet / "compiler-diagnostic.json").read_text())
    assert diagnostic["module"] == row and diagnostic["run_id"] == 47259166210
    assert diagnostic["actual_receipt_sha256"] == RECEIPT_SHA
    assert diagnostic["overall_helper_check_passed"] is False

    provenance = json.loads((packet / "source-provenance.json").read_text())
    assert provenance["source_sha256"] == NEW_SHA and provenance["new_lean_uncompiled"] is True
    assert provenance["all_definitions_unchanged"] is True
    assert provenance["all_theorem_statements_unchanged"] is True
    for saved in provenance["protected_workspace_inputs"]:
        path = workspace / saved["path"]
        assert path.stat().st_size == saved["bytes"] and sha(path) == saved["sha256"]
    for saved in provenance["dependencies"]:
        dependency = packet / saved["copied_to"]
        assert dependency.stat().st_size == saved["bytes"] and sha(dependency) == saved["sha256"]
        assert dependency.read_bytes() == (workspace / saved["path"]).read_bytes()
        dependency_row = rows[dependency.stem]
        assert dependency_row["source_sha256"] == saved["sha256"]
        assert dependency_row["kernel_compile_success"] is True
    assert (packet / "reference/prior-MANIFEST.json").read_bytes() == (original / "MANIFEST.json").read_bytes()
    prior_manifest = check_manifest(original)
    manifest = check_manifest(packet) if args.check_manifest else None
    result = {
        "status": "EXACT_THREE_BRANCH_PROOF_REPAIR_STATIC_CHECK_PASSED_UNCOMPILED",
        "checked_at_utc": datetime.now(timezone.utc).isoformat(),
        "source_sha256": NEW_SHA, "source_bytes": new_path.stat().st_size,
        "exact_three_branch_replacements": True,
        "all_definitions_and_theorem_statements_unchanged": True,
        "all_other_proof_bodies_unchanged": True,
        "theorem_count": 16, "actual_failed_receipt_sha256": RECEIPT_SHA,
        "actual_failed_source_compile_seconds": row["elapsed_seconds"],
        "actual_partial_axiom_report_count": 149,
        "copied_dependencies_compiled_in_actual_v3": True,
        "prior_manifest": prior_manifest, "manifest_checked": manifest,
        "kernel_checked": False, "lean_executed_for_this_repair": False,
        "network_requests": 0, "sat_searches": 0, "shared_state_changes": False,
        "official_checked": False, "full_root_accepted": False, "publication_ready": False,
        "scope": "Exact source repair, declaration identity, dependency pins and real failure provenance only; no Lean execution or acceptance."
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
