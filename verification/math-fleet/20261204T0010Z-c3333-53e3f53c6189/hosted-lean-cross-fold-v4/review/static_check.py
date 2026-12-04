#!/usr/bin/env python3
"""Focused CrossFold V4 packet check; no Lean, network, controls or source checker runs."""
import argparse
import ast
import difflib
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
OLD_SOURCE = "203ac223a69f21ec7f6bb9ad732e4d1619be3b3f5cc74c1096ef7272fcb927b9"
NEW_SOURCE = "2522ef6ac67d3b6db7b626a0a0dd471ecf942150528f63aa2bad95c8f8f4f4ac"
SOURCE_MANIFEST = "ff5be34ed0c468b71e2f4ff288312ddaa7fd85f8225354e029803d5065eb2219"
BASELINE_MANIFEST = "bb3f773f10eb287a60cc4407e101d19c00ab6a9607ec5f308f12d3ee4f0d2aa7"
NAMES = ["Geometry35", "Sinz35", "Encoding35", "CounterGates35Review", "SignedGateAssembly35Review",
         "WeightedNetwork35Review", "CrossExtension35Review", "CrossFold35Review"]


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def read(p):
    return json.loads(Path(p).read_text())


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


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
    return {"sha256": sha(folder / "MANIFEST.json"), "bound_files": len(names),
            "bound_bytes": sum(row["bytes"] for row in mf["files"])}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    p = args.packet.resolve()
    w = p.parent
    old = w / "hosted-lean-cross-fold-v3"
    source = w / "c3333-cross-fold-preparation-v3"
    checks = {}
    for f in p.rglob("*.py"):
        ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"):
        read(f)
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    d = load("cross_fold_v4_driver", p / "run_hosted.py")
    r = d.request(p)
    before = read(old / "helper-request.json")
    assert d.MODULES == NAMES and d.ORIGINAL_MODULES == ["Geometry35", "Sinz35", "Encoding35"]
    assert (d.THEOREM_COUNT, d.DEPENDENCY_THEOREM_COUNT, d.NEW_THEOREM_COUNT) == (87, 74, 13)
    assert r["packet_kind"] == "hosted_cross_fold" and r["packet_revision"] == 4
    assert [len(m["declarations"]) for m in r["modules"]] == [23, 7, 7, 6, 11, 11, 9, 13]
    assert r["pins"] == before["pins"] == d.PINS
    assert d.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    assert r["modules"][:-1] == before["modules"][:-1]
    for m, prior in zip(r["modules"], before["modules"], strict=True):
        for key in ["name", "source", "imports", "local_imports", "declarations"]:
            assert m[key] == prior[key]
        assert (p / m["source"]).read_bytes() == (w / m["local_review_source"]).read_bytes()
        if m["name"] != "CrossFold35Review":
            assert (p / m["source"]).read_bytes() == (old / prior["source"]).read_bytes()
    assert set(r) - set(before) == {"earlier_failed_v2_request"}
    assert r["earlier_failed_v2_request"] == before["previous_failed_request"]
    for key in set(before) - {"packet_revision", "modules", "publication", "new_theorem_count_baseline", "previous_failed_request", "source_repair", "prior_hosted_packet_manifest_sha256"}:
        assert r[key] == before[key]
    assert (r["currently_accepted_unique_modules"], r["currently_accepted_unique_reports"], r["pending_fold_reports"]) == (7, 74, 13)
    assert r["new_modules_kernel_checked"] is False and r["hosted_job_started"] is False
    names = [name for m in r["modules"] for name in m["declarations"]]
    assert len(names) == len(set(names)) == 87
    assert (p / "review/A214294IndependentHelperAudit.lean").read_text() == d.audit_source(r)
    assert (p / "review/A214294IndependentHelperAudit.lean").read_bytes() == (old / "review/A214294IndependentHelperAudit.lean").read_bytes()
    checks["same_eight_module_87_report_closure_original_three_and_seven_dependency_bytes"] = "PASS"
    fold = p / "derived/CrossFold35Review.lean"
    prior_fold = p / "reference/CrossFold35Review.v2.lean"
    assert fold.stat().st_size == 11003 and sha(fold) == NEW_SOURCE
    assert prior_fold.stat().st_size == 10989 and sha(prior_fold) == OLD_SOURCE
    assert prior_fold.read_bytes() == (old / "derived/CrossFold35Review.lean").read_bytes()
    assert d.source_policy(fold)["declared_theorems"] == d.source_policy(prior_fold)["declared_theorems"] == r["modules"][-1]["declarations"]
    assert re.findall(r"^(?:import|set_option|#print) .*$", fold.read_text(), re.M) == re.findall(r"^(?:import|set_option|#print) .*$", prior_fold.read_text(), re.M)
    assert re.search(r"\bset_option\b", d.lean_code(fold.read_text())) is None
    diff = "".join(difflib.unified_diff(prior_fold.read_text().splitlines(True), fold.read_text().splitlines(True),
        fromfile="CrossFold35Review.v2.lean", tofile="CrossFold35Review.v3.lean"))
    assert (p / "reference/fold-source-source.diff").read_text() == diff
    needle = b"          rw [parts.1, ih (bound + 2) rest parts.2]\n"
    assert prior_fold.read_bytes().count(needle) == 1
    assert fold.read_bytes() == prior_fold.read_bytes().replace(needle, needle + b"          rfl\n", 1)
    assert sha(p / "reference/fold-source-SOURCE_REVIEW.json") == "391e02538a3e0945918abaed73793df620e431bc7506aba4ee77119bebcffd37"
    assert sha(p / "reference/historical-fold-v2-SOURCE_REVIEW.json") == "e91cedd41dd759079ee75ae1b682524225a854d63ac2c3fe19625ef837580bce"
    assert sha(p / "reference/failed-cross-fold-v3-result-analysis.json") == "463660e56db596284d927801fffb827a3f49b201c87619adcfce3154d34a13e7"
    assert r["source_repair"]["added_line"] == "          rfl\n" and r["source_repair"]["added_bytes"] == 14
    assert r["source_repair"]["changed_theorem_bodies"] == ["freshSequence_take"]
    assert r["source_repair"]["source_diff_sha256"] == sha(p / "reference/fold-source-source.diff")
    assert read(p / "reference/fold-source-MANIFEST.json")["theorems"] == r["modules"][-1]["declarations"]
    checks["exact_reviewed_one_line_rfl_same_13_statements_data_options_and_reports"] = "PASS"

    rawpath = p / "reference/failed-cross-fold-v3-helper-receipt.json"
    assert rawpath.stat().st_size == 31267 and sha(rawpath) == "11982f86712043144233f8c4f24aa3870c2adb467b17ed488651f67244e1d0ac"
    raw = read(rawpath)
    assert raw["packet_kind"] == "hosted_cross_fold" and raw["packet_revision"] == 3
    assert raw["evidence_commit"] == "e9825e01f4ef448eedb895a9b91c0338109ba2bd"
    assert raw["request_sha256"] == sha(old / "helper-request.json") == "13c7bbd3306366af9fe0b0002488ffc6392c14d3ec13347823eb946bae554aa7"
    assert raw["helper_check_passed"] is False and raw["kernel_compile_success"] is False and raw["pinned_inputs_verified"] is True
    assert raw["observed_axiom_report_count"] == 74 and raw["diagnostic_audit_scope"] == "successful_modules_only"
    assert raw["diagnostic_failed_modules"] == ["CrossFold35Review"] and raw["diagnostic_skipped_modules"] == []
    rows = {x["module"]: x for x in raw["compile_ledger"]["modules"]}
    failed = rows["CrossFold35Review"]
    assert failed == r["previous_failed_request"]["failed_module_row"]
    assert (failed["source_sha256"], failed["exit_code"], failed["stopped_for"]) == (OLD_SOURCE, 1, None)
    assert failed["elapsed_seconds"] == 4.003649664999983 and failed["timeout_seconds"] == 180
    assert failed["json_parse_error_lines"] == []
    errors = failed["compiler_errors"]
    assert len(errors) == 1 and errors[0]["kind"] == "Tactic.unsolvedGoals"
    assert errors[0]["pos"] == {"column": 23, "line": 155} and errors[0]["endPos"] == {"column": 51, "line": 161}
    assert errors[0]["data"].endswith("⊢ (true && true) = true")
    assert all(int(line.split()[1]) == 0 for key in ["before", "after"] for line in failed["cgroup_memory_events_" + key].splitlines())
    for m in r["modules"][:-1]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"] == m["sha256"]
        assert all(name in raw["axioms"] and set(raw["axioms"][name]) <= d.ALLOWED_AXIOMS for name in m["declarations"])
    assert set(raw["axioms"]) == {n for m in r["modules"][:-1] for n in m["declarations"]}
    checks["actual_v3_one_residual_boolean_goal_74_allowed_dependency_reports_zero_memory"] = "PASS"
    integrity_path = p / "reference/failed-cross-fold-v3-artifact-integrity.json"
    assert sha(integrity_path) == "e25b80baa272709917ca8ec94901197add60538b2e38c6f586f3ef3fb68d0900"
    integrity = read(integrity_path)
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"] == sha(rawpath)
    assert integrity["run_id"] == 47295296843 and integrity["commit"] == raw["evidence_commit"]
    assert integrity["zip_bytes"] == 6030730 and integrity["zip_sha256"] == "d11dc1dc8b83a4c0581c0538eb42eb6038c1c4a7fce98e35f700b6ed627d7abc"
    assert integrity["failed_or_skipped_modules_have_no_olean"] is True and integrity["all_successful_olean_hashes_match"] is True
    checks["genuine_complete_failed_artifact_integrity_reference"] = "PASS"

    assert r["weighted_v4_sealing_gate"] == before["weighted_v4_sealing_gate"]
    gatepath = p / "review/weighted_acceptance_gate.py"
    assert gatepath.read_bytes() == (old / "review/weighted_acceptance_gate.py").read_bytes()
    prerequisite = load("accepted_weighted_gate", gatepath).verify(p)
    assert prerequisite["module_count"] == 6 and prerequisite["report_count"] == 65 and prerequisite["all_recovery_gates_passed"] == 23
    checks["unchanged_mandatory_genuine_weighted_v4_gate_65_reports_23_recovery_gates"] = "PASS"
    crosspath = p / "reference/accepted-cross-extension-helper-receipt.json"
    assert sha(crosspath) == "0857810388b084a3879ec94b2b61e658f60f88b6ade007af1abc717dd35c8b4d"
    cross = read(crosspath)
    assert cross["helper_check_passed"] is True and cross["kernel_compile_success"] is True and cross["axioms_allowed"] is True and cross["pinned_inputs_verified"] is True
    assert cross["observed_axiom_report_count"] == 63 and cross["diagnostic_audit_scope"] == "all_modules"
    assert cross["missing_axiom_reports"] == cross["duplicate_axiom_reports"] == cross["audit_json_parse_error_lines"] == []
    cross_modules = r["modules"][:5] + [r["modules"][6]]
    assert cross["source_sha256"] == {m["name"]: m["sha256"] for m in cross_modules}
    assert set(cross["axioms"]) == {n for m in cross_modules for n in m["declarations"]}
    assert all(set(v) <= d.ALLOWED_AXIOMS for v in cross["axioms"].values())
    assert sha(p / "reference/accepted-cross-extension-artifact-integrity.json") == "974fd49f0feed63c8ffc0b172d3160e4cbce86d348ab33223beb8af8e9e2f952"
    assert read(p / "reference/accepted-cross-extension-artifact-integrity.json")["integrity_passed"] is True
    weighted_raw = read(p / "reference/accepted-weighted-v4-helper-receipt.json")
    assert len(set(cross["axioms"]) & set(weighted_raw["axioms"])) == 54
    assert set(cross["axioms"]) | set(weighted_raw["axioms"]) == set(raw["axioms"])
    checks["genuine_cross_extension_union_remains_seven_modules_74_unique_reports"] = "PASS"

    cfg = read(p / "review/update-map.json")
    replacements = {OLD_SOURCE: NEW_SOURCE, "PACKET_REVISION = 3": "PACKET_REVISION = 4",
                    "Expected the isolated cross fold v3 request": "Expected the isolated cross fold v4 request"}
    assert cfg["exact_driver_replacements"] == replacements
    assert cfg["baseline_packet"] == old.name and cfg["baseline_manifest_sha256"] == BASELINE_MANIFEST
    expected = (old / "run_hosted.py").read_text()
    for a, b in replacements.items():
        assert expected.count(a) == 1
        expected = expected.replace(a, b, 1)
    assert (p / "run_hosted.py").read_text() == expected
    assert (p / "run_hosted.sh").read_bytes() == (old / "run_hosted.sh").read_bytes()
    assert d.MODULE_SECONDS == dict(zip(NAMES, [480, 480, 480, 120, 300, 300, 180, 180]))
    assert (d.COMPILE_SECONDS, d.AUDIT_SECONDS, d.RESERVE_BYTES) == (1500, 180, 512 * 1024 * 1024)
    checks["whole_driver_only_source_hash_revision_label_same_strict_8_87_resources"] = "PASS"
    workflow_text = (old / "replay.yml").read_text().replace(old.name, p.name)
    assert (p / "replay.yml").read_text() == workflow_text
    workflow = yaml.load(workflow_text, Loader=yaml.BaseLoader)
    remote = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/" + p.name
    paths = [".github/workflows/c3333-cross-fold.yml"] + [remote + "/" + x for x in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]]
    paths += [remote + "/" + m["source"] for m in r["modules"]] + [remote + "/reference/" + x for x in ["pinned-statement.lean", "lake-manifest.json"]]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 14
    assert workflow["on"]["push"]["branches"] == ["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"] == {"group": "c3333-cross-fold-53e3f53c6189", "cancel-in-progress": "false"}
    assert workflow["permissions"] == {"contents": "read"} and r["publication"]["remote_packet"] == remote
    checks["workflow_prefix_only_fourteen_paths_same_finalizer_upload_group_permissions"] = "PASS"

    assert manifest_check(old)["sha256"] == sha(p / "reference/runtime-cross-fold-v3-MANIFEST.json") == BASELINE_MANIFEST
    assert manifest_check(source)["sha256"] == sha(p / "reference/fold-source-MANIFEST.json") == SOURCE_MANIFEST
    assert r["modules"][-1]["local_review_manifest_sha256"] == SOURCE_MANIFEST
    blocked = w / "hosted-lean-cross-fold-v1"
    assert sha(blocked / "SCAFFOLD-CHECKPOINT.json") == "6641603bc7cce9d8b20e573c71fefa4bf6791589c602e9db21873a06d0fd40e1"
    assert read(blocked / "UNSEALED.json")["gate"]["satisfied"] is False and not (blocked / "MANIFEST.json").exists()
    checks["frozen_failed_v3_source_repair_and_historical_blocked_v1_preserved"] = "PASS"
    provenance = read(p / "source-provenance.json")
    for name, row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = w / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for f in p.rglob("*"):
        if f.is_file():
            assert f.suffix != ".zip" and re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None
    checks["provenance_exact_input_hashes_no_zip_or_private_token"] = "PASS"
    result = {"status": "CROSS_FOLD_V4_STATIC_PASS_REPAIRED_FOLD_UNCOMPILED", "packet_kind": "hosted_cross_fold",
              "packet_revision": 4, "module_count": 8, "theorem_count": 87, "dependency_theorem_count": 74,
              "new_theorem_count": 13, "weighted_acceptance_gate": prerequisite,
              "request_sha256": sha(p / "helper-request.json"), "driver_sha256": sha(p / "run_hosted.py"),
              "workflow_sha256": sha(p / "replay.yml"), "checks": checks,
              "manifest_checked": manifest_check(p) if args.check_manifest else None,
              "lean_executed": False, "kernel_checked": False, "controls_rerun": False,
              "source_author_checker_rerun": False, "network_requests": 0, "git_writes": 0,
              "hosted_jobs_started": 0, "official_checked": False, "full_root_accepted": False, "publication_ready": False}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
