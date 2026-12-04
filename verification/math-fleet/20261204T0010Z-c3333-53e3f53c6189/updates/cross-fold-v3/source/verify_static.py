#!/usr/bin/env python3
"""Check the exact two-body Fold repair and actual failure bindings; never run Lean."""
import argparse
import ast
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
SOURCE_SHA = "203ac223a69f21ec7f6bb9ad732e4d1619be3b3f5cc74c1096ef7272fcb927b9"
PRIOR_SHA = "b39f734c8a527510a1dca690774eeda7292a20b357edabe24f6c5568f5cc8735"
FAILURE_SHA = "c10fd32f57ba285a99c855665376fa05bc5d4b838fd24b567752a67a79c58228"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def manifest_check(folder):
    mf = read(folder / "MANIFEST.json")
    names = set()
    for row in mf["files"]:
        relative = Path(row["path"])
        assert not relative.is_absolute() and ".." not in relative.parts and row["path"] not in names
        names.add(row["path"])
        f = folder / relative
        assert f.is_file() and not f.is_symlink()
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()} == names | {"MANIFEST.json"}
    return {"sha256": sha(folder / "MANIFEST.json"), "bound_files": len(names)}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    p = Path(__file__).resolve().parent
    w = p.parent
    old = w / "c3333-cross-fold-preparation-v1"
    checks = {}
    for f in p.rglob("*.py"):
        ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"):
        read(f)
    source_path = p / "CrossFold35Review.lean"
    prior_path = p / "reference/CrossFold35Review.v1.lean"
    assert source_path.stat().st_size == 10989 and sha(source_path) == SOURCE_SHA
    assert prior_path.stat().st_size == 10994 and sha(prior_path) == PRIOR_SHA
    assert prior_path.read_bytes() == (old / "CrossFold35Review.lean").read_bytes()
    checks["syntax_and_exact_source_pins"] = "PASS"
    a = """        rcases List.mem_cons.mp member with rfl | member
        · exact gate_truth_preserved (bound + 2) gate (extendGate bound gate assign)
            (extendGates (bound + 2) rest (extendGate bound gate assign))
            (fresh_gate_support bound gate parts.1) tail.1 one.1
"""
    b = """        rcases List.mem_cons.mp member with same | member
        · subst other
          exact gate_truth_preserved (bound + 2) gate (extendGate bound gate assign)
            (extendGates (bound + 2) rest (extendGate bound gate assign))
            (fresh_gate_support bound gate parts.1) tail.1 one.1
"""
    c = "          exact Bool.and_eq_true.mpr ⟨parts.1, ih (bound + 2) rest parts.2⟩\n"
    d = "          rw [parts.1, ih (bound + 2) rest parts.2]\n"
    prior, source = prior_path.read_text(), source_path.read_text()
    assert prior.count(a) == prior.count(c) == 1
    assert source == prior.replace(a, b, 1).replace(c, d, 1)
    assert (p / "source.diff").read_text() == "".join(difflib.unified_diff(
        prior.splitlines(True), source.splitlines(True),
        fromfile="CrossFold35Review.v1.lean", tofile="CrossFold35Review.v2.lean"))
    checks["only_two_reported_proof_body_sites_changed"] = "PASS"
    driver_path = w / "hosted-lean-cross-fold-v2/run_hosted.py"
    assert sha(driver_path) == "4f56a25391a968925f31df475ff8e53a40d7d4495659ee97a82f090ab6e2aba8"
    spec = importlib.util.spec_from_file_location("fold_source_policy", driver_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    inventory = read(p / "theorem-inventory.json")
    names = inventory["theorems"]
    assert len(names) == len(set(names)) == 13
    assert module.source_policy(source_path)["declared_theorems"] == module.source_policy(prior_path)["declared_theorems"] == names
    assert re.findall(r"^#print axioms (\S+)\s*$", source, re.M) == [name.rsplit(".", 1)[1] for name in names]
    assert re.findall(r"^(?:import|set_option|#print) .*$", prior, re.M) == re.findall(r"^(?:import|set_option|#print) .*$", source, re.M)
    assert re.findall(r"^import (\S+)\s*$", source, re.M) == ["CrossExtension35Review", "WeightedNetwork35Review"]
    assert source.count("decide +kernel") == prior.count("decide +kernel") == 1
    checks["all_13_statements_data_definitions_imports_options_reports_retained"] = "PASS"
    checks["unchanged_strict_source_policy_and_finite_allocation_certificate"] = "PASS"
    raw_path = p / "reference/failed-cross-fold-v2-helper-receipt.json"
    assert raw_path.stat().st_size == 32928 and sha(raw_path) == FAILURE_SHA
    raw = read(raw_path)
    assert raw["evidence_commit"] == "b0bbf3bd23c0a8e0d0485228299dea688e3c013c"
    assert raw["request_sha256"] == "3d623a2c0cd2342b408dd9425c00832b69640b166d24d918dc424517189c4d55"
    assert raw["helper_check_passed"] is False and raw["kernel_compile_success"] is False
    assert raw["pinned_inputs_verified"] is True and raw["observed_axiom_report_count"] == 74
    assert raw["diagnostic_audit_scope"] == "successful_modules_only"
    assert raw["diagnostic_failed_modules"] == ["CrossFold35Review"] and raw["diagnostic_skipped_modules"] == []
    row = next(x for x in raw["compile_ledger"]["modules"] if x["module"] == "CrossFold35Review")
    assert row["source_sha256"] == PRIOR_SHA and row["exit_code"] == 1 and row["stopped_for"] is None
    assert row["elapsed_seconds"] == 3.6038679430000116 and row["timeout_seconds"] == 180
    assert row["json_parse_error_lines"] == []
    errors = row["compiler_errors"]
    assert [(e["pos"]["line"], e["pos"]["column"]) for e in errors] == [(138, 49), (138, 72), (139, 60), (140, 38), (160, 16)]
    assert [e["data"] for e in errors] == ["Unknown identifier `gate`"] * 4 + ["Unknown constant `Bool.and_eq_true.mpr`"]
    assert all(int(line.split()[1]) == 0 for key in ["before", "after"] for line in row["cgroup_memory_events_" + key].splitlines())
    checks["genuine_five_error_failure_no_timeout_or_memory_event"] = "PASS"
    integrity_path = p / "reference/failed-cross-fold-v2-artifact-integrity.json"
    assert integrity_path.stat().st_size == 12565 and sha(integrity_path) == "722a61a37bc81b3a8b69182a86776e6a778c4a6d9dac147fcc3ab97eb41a1caa"
    integrity = read(integrity_path)
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"] == FAILURE_SHA
    assert integrity["run_id"] == 47292752305 and integrity["axiom_report_count"] == 74
    assert integrity["zip_bytes"] == 6030228 and integrity["zip_sha256"] == "b509e05ed968a80592a390b8bd57693ea07b09498bcd974e0ec6062715a6daf2"
    checks["actual_full_artifact_integrity_text_bound_without_zip_copy"] = "PASS"
    request = read(w / "hosted-lean-cross-fold-v2/helper-request.json")
    rows = {x["module"]: x for x in raw["compile_ledger"]["modules"]}
    for entry in request["modules"][:-1]:
        observed = rows[entry["name"]]
        assert observed["kernel_compile_success"] is True and observed["source_sha256"] == entry["sha256"]
        assert all(name in raw["axioms"] and set(raw["axioms"][name]) <= module.ALLOWED_AXIOMS for name in entry["declarations"])
    checks["seven_exact_dependencies_74_allowed_reports_remain_successful"] = "PASS"
    provenance = read(p / "source-provenance.json")
    for entry in provenance["current_exact_dependencies"]:
        f = w / entry["path"]
        assert f.stat().st_size == entry["bytes"] and sha(f) == entry["sha256"]
    peer = p / "SOURCE_REVIEW.json"
    assert peer.stat().st_size == provenance["independent_source_review"]["bytes"]
    assert sha(peer) == provenance["independent_source_review"]["sha256"]
    assert SOURCE_SHA in peer.read_text() and FAILURE_SHA in peer.read_text()
    assert provenance["scope"]["new_source_uncompiled"] is True
    for key in ["lean_executed", "kernel_checked", "source_policy_changed", "runtime_caps_changed", "solver_or_controls_run", "frozen_packets_modified", "official_checked", "full_root_accepted", "publication_ready"]:
        assert provenance["scope"][key] is False
    checks["independent_review_current_dependency_pins_and_uncompiled_scope"] = "PASS"
    assert manifest_check(old)["sha256"] == sha(p / "reference/prior-source-MANIFEST.json") == "a3b5777432910b9f3d72ff7488e1ccbfd3e074b637091dbbc58ce18ce2721439"
    for f in p.rglob("*"):
        if f.is_file():
            assert f.suffix != ".zip" and re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None
    checks["frozen_predecessor_manifest_unchanged_and_no_private_tokens"] = "PASS"
    result = {"status": "EXACT_TWO_BODY_REPAIR_STATIC_PASS_UNCOMPILED", "revision": 2,
              "source_sha256": SOURCE_SHA, "theorem_count": 13, "checks": checks,
              "manifest_checked": manifest_check(p) if args.check_manifest else None,
              "lean_executed": False, "kernel_checked": False, "resource_improvement_claimed": False,
              "historical_controls_rerun": False, "network_requests": 0,
              "official_checked": False, "full_root_accepted": False, "publication_ready": False}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
