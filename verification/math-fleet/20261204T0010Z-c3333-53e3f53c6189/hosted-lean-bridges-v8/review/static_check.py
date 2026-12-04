#!/usr/bin/env python3
"""Verify the exact full request and its recovered L8 prerequisite offline."""
import argparse
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
OLD = "8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8"
NEW = "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
BASE_MANIFEST = "e5597c3659d71aa23eede80c2ab7e1c242f80fa133e10f313408555f68f45f3d"
SOURCE_MANIFEST = "d4847267b30d2fef4ab8bb242412ed5f96fbe01853d763109d583ba908a85836"
FAIL = "47f4d4cd560abe5093336643efcc11e2ca117d435776e2f3f70a649cdc24d58c"
PASS = "dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af"
L_SOURCE = "90ecb931f9cd6480a7ef9ac4ff39755adb7b91ba2ad5171659929d87aa7bbe70"
AUDIT = "A214294IndependentHelperAudit"


def read(path):
    return json.loads(path.read_bytes())


def meta(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def manifest_check(folder):
    index = read(folder / "MANIFEST.json")
    inventory = {}
    for row in index["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and str(rel) not in inventory
        file = folder / rel
        assert file.is_file() and not file.is_symlink()
        details = meta(file)
        assert details == {k: row[k] for k in details}
        inventory[str(rel)] = details
    actual = {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}
    assert actual == set(inventory) | {"MANIFEST.json"}
    return {"sha256": meta(folder / "MANIFEST.json")["sha256"], "bound_files": len(inventory),
            "bound_bytes": sum(row["bytes"] for row in inventory.values())}


def theorem_names(request):
    return [name for module in request["modules"] for name in module["declarations"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    packet = args.packet.resolve()
    root = packet.parent
    baseline = root / "hosted-lean-bridges-v7"
    source_packet = root / "c3333-pattern-normalization-review-v7"
    ref = packet / "reference"
    checks = {}
    for file in packet.rglob("*.py"):
        ast.parse(file.read_text(), filename=str(file))
    for file in packet.rglob("*.json"):
        read(file)
    subprocess.run(["bash", "-n", str(packet / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"

    spec = importlib.util.spec_from_file_location("bridge_v8_offline_review", packet / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(packet)
    old = read(baseline / "helper-request.json")
    assert request["packet_kind"] == "hosted_lean_bridges" and request["packet_revision"] == 8
    assert (driver.THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT, driver.NEW_THEOREM_COUNT) == (191, 53, 138)
    assert request["pins"] == old["pins"] == driver.PINS
    assert driver.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    assert driver.ORIGINAL_MODULES == ["Geometry35", "Sinz35", "Encoding35"]
    modules = request["modules"]
    names = theorem_names(request)
    assert names == theorem_names(old) and len(names) == len(set(names)) == 191
    assert [len(m["declarations"]) for m in modules] == [23,7,7,3,8,5,11,6,37,42,16,26]
    assert (request["previously_checked_exact_module_count"], request["previously_checked_exact_report_count"],
            request["reports_pending_corrected_sources"]) == (11, 165, 26)
    assert request["all_191_report_names_retained"] and request["preserves_all_original_189_reports"]
    assert request["additional_helper_declarations"] == old["additional_helper_declarations"]
    assert request["new_public_helpers_added_this_revision"] == 0
    assert all(request[k] is False for k in ["new_modules_kernel_checked", "hosted_job_started",
                                             "official_checked", "full_root_accepted", "publication_ready"])
    seen = set()
    for current, prior in zip(modules, old["modules"], strict=True):
        for key in ["name", "source", "imports", "local_imports", "declarations"]:
            assert current[key] == prior[key]
        assert set(current["local_imports"]) <= seen
        seen.add(current["name"])
        path = packet / current["source"]
        assert meta(path) == {k: current[k] for k in ["bytes", "sha256"]}
        assert path.read_bytes() == (root / current["local_review_source"]).read_bytes()
        if current is not modules[-1]:
            assert path.read_bytes() == (baseline / prior["source"]).read_bytes()
        if current["name"] in driver.ORIGINAL_MODULES:
            assert all(current[k] == prior[k] for k in ["original_path", "source_commit", "source_repository"])
    audit_file = Path("review") / (AUDIT + ".lean")
    assert driver.audit_source(request) == (packet / audit_file).read_text() == (baseline / audit_file).read_text()
    assert re.findall(r"^#print axioms (\S+)$", (packet / audit_file).read_text(), re.M) == names
    checks["twelve_exact_sources_topology_original_three_and_191_report_audit"] = "PASS"

    pattern = modules[-1]
    full = packet / pattern["source"]
    previous = ref / "old-full-pattern.lean"
    assert meta(full) == {"bytes": 38944, "sha256": NEW}
    assert meta(previous) == {"bytes": 38818, "sha256": OLD}
    assert previous.read_bytes() == (baseline / pattern["source"]).read_bytes()
    assert full.read_bytes() == (source_packet / "PatternNormalization35Review.lean").read_bytes()
    assert pattern["full_module_kernel_checked"] is False and pattern["candidate_prefix_reports"] == 8
    header = ("theorem transposeRaw_parity (i : PatternIndex) :\n"
              "    transposeRaw i =\n      if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by\n")
    marker = "\n#check transposeRaw_parity"
    prior_text, current_text = previous.read_text(), full.read_text()
    assert prior_text.count(header) == current_text.count(header) == 1
    prior_prefix, prior_tail = prior_text.split(header)
    new_prefix, new_tail = current_text.split(header)
    prior_body, prior_suffix = prior_tail.split(marker)
    new_body, new_suffix = new_tail.split(marker)
    assert prior_prefix == new_prefix and prior_suffix == new_suffix
    assert (len(prior_body.encode()), len(new_body.encode())) == (514, 640)
    assert new_body == (ref / "pattern-v7-PROOF_BODY.txt").read_text()
    assert "getElem!_pos (Array.ofFn f) j.val hi" in new_body
    assert driver.source_policy(full)["declared_theorems"] == read(ref / "pattern-v7-theorem-inventory.json")["theorems"] == pattern["declarations"]
    assert len(re.findall(r"^#check ", current_text, re.M)) == 16
    checks["single_full_proof_body_changed_same_data_other_bodies_26_original_namespace_reports"] = "PASS"

    raw = ref / "failed-full-v7-helper-receipt.json"
    assert meta(raw) == {"bytes": 58062, "sha256": FAIL}
    failed = read(raw)
    previous_meta = request["previous_bridge_failure"]
    assert previous_meta["run_id"] == 47287306446 and previous_meta["job_id"] == 144886987132
    assert failed["helper_check_passed"] is False and failed["kernel_compile_success"] is False
    assert failed["pinned_inputs_verified"] is True and failed["pins"] == request["pins"]
    assert failed["evidence_commit"] == "0dea63e172ab4f85897b0bc35847ee1f88653099"
    assert failed["request_sha256"] == meta(ref / "old-hosted-v7-helper-request.json")["sha256"] == meta(baseline / "helper-request.json")["sha256"]
    assert failed["diagnostic_audit_scope"] == "successful_modules_only" and failed["observed_axiom_report_count"] == 165
    assert failed["diagnostic_failed_modules"] == [pattern["name"]] and not failed["diagnostic_skipped_modules"]
    failed_ledger = failed["compile_ledger"]
    assert failed_ledger["audit"]["kernel_compile_success"] is True and failed_ledger["audit_theorem_names"] == names[:-26]
    assert set(failed["axioms"]) == set(names[:-26]) and all(set(a) <= driver.ALLOWED_AXIOMS for a in failed["axioms"].values())
    for m, row in zip(modules[:-1], failed_ledger["modules"][:-1], strict=True):
        assert (row["module"], row["source_sha256"], row["kernel_compile_success"]) == (m["name"], m["sha256"], True)
    failed_row = failed_ledger["modules"][-1]
    assert (failed_row["source_sha256"], failed_row["exit_code"], failed_row["stopped_for"], failed_row["timeout_seconds"]) == (OLD, -15, "module_timeout", 900)
    assert failed_row["elapsed_seconds"] == 900.351152729
    errors = failed_row["compiler_errors"]
    assert [e["pos"]["line"] for e in errors] == [823,840,851,864]
    assert errors[0]["kind"] == "runtime.maxHeartbeats" and "20000000" in errors[0]["data"] and "whnf" in errors[0]["data"]
    assert all("unknown constant" in e["data"] and "transposeRaw_parity" in e["data"] for e in errors[1:])
    prior_integrity = read(ref / "failed-full-v7-artifact-integrity.json")
    assert prior_integrity["integrity_passed"] and prior_integrity["raw_receipt_sha256"] == FAIL
    assert prior_integrity["run_id"] == previous_meta["run_id"] and prior_integrity["axiom_report_count"] == 165
    checks["genuine_full_v7_partial_audit_165_exact_declarations_and_recorded_pattern_failure"] = "PASS"

    success_file = ref / "accepted-L8-helper-receipt.json"
    assert meta(success_file) == {"bytes": 22592, "sha256": PASS}
    accepted = read(success_file)
    prefix_request_file = ref / "accepted-L8-helper-request.json"
    signed_request = read(prefix_request_file)
    prefix_names = theorem_names(signed_request)
    recovery = read(ref / "accepted-L8-receipt-readback.json")
    integrity = read(ref / "accepted-L8-artifact-integrity.json")
    identity = read(ref / "accepted-L8-expected-identity.json")
    recorded = request["latest_symbolic_prefix_diagnostic"]
    assert recorded["accepted"] and recorded["full_module_kernel_checked"] is False and recorded["diagnostic_reports_added_to_full_inventory"] == 0
    assert accepted["request_sha256"] == meta(prefix_request_file)["sha256"] == recorded["request_sha256"] == "7bf4e7c6bf19cb769072585c1ba1c79c5130b65871df820a3f10e0cd38eecbe7"
    assert accepted["packet_kind"] == "hosted_pattern_symbolic_prefix" and accepted["packet_revision"] == 2
    assert accepted["evidence_commit"] == recovery["commit"] == integrity["commit"] == recorded["evidence_commit"] == "bb287f39c9347eebc77febb8d43ddbe2cc3eb8dd"
    assert accepted["pins"] == signed_request["pins"] == request["pins"]
    for k in ["helper_check_passed", "pinned_inputs_verified", "axioms_allowed", "kernel_compile_success"]:
        assert accepted[k] is True
    assert accepted["exit_code"] == 0 and accepted["module_count"] == 3 and accepted["theorem_count"] == accepted["observed_axiom_report_count"] == 68
    assert accepted["diagnostic_audit_scope"] == "all_modules" and accepted["diagnostic_failed_modules"] == accepted["diagnostic_skipped_modules"] == []
    assert accepted["missing_axiom_reports"] == accepted["duplicate_axiom_reports"] == accepted["audit_json_parse_error_lines"] == []
    assert len(prefix_names) == len(set(prefix_names)) == 68 and set(accepted["axioms"]) == set(prefix_names)
    assert all(set(axioms) <= driver.ALLOWED_AXIOMS for axioms in accepted["axioms"].values())
    ledger = accepted["compile_ledger"]
    assert ledger["all_modules_compiled"] and ledger["audit_scope"] == "all_modules" and ledger["audit_theorem_names"] == prefix_names
    assert ledger["audit_module_names"] == ["Geometry35", "PhysicalSymmetry35Review", "PatternPrefixLReview"]
    assert ledger["audit"]["kernel_compile_success"] and ledger["audit"]["module"] == AUDIT
    for module, row in zip(signed_request["modules"], ledger["modules"], strict=True):
        assert row["module"] == module["name"] and row["source_sha256"] == accepted["source_sha256"][module["name"]] == module["sha256"]
        assert row["kernel_compile_success"] and row["exit_code"] == 0 and row["stopped_for"] is None
        assert row["compiler_errors"] == row["json_parse_error_lines"] == [] and row["olean_sha256"]
    prefix_row = ledger["modules"][-1]
    assert prefix_row["source_sha256"] == L_SOURCE and prefix_row["elapsed_seconds"] == 26.222999439999967 and prefix_row["timeout_seconds"] == 180
    stats = prefix_row["cgroup_memory_events_before"]
    assert stats == prefix_row["cgroup_memory_events_after"] and stats and all(int(line.split()[1]) == 0 for line in stats.splitlines())
    assert recorded["run_id"] == recovery["run_id"] == integrity["run_id"] == identity["run_id"] == 47296906916
    assert recorded["job_id"] == recovery["job_id"] == identity["job_id"] == 144918585170
    assert recovery["expected_identity"] == identity and recovery["receipt_sha256"] == integrity["raw_receipt_sha256"] == recorded["receipt_sha256"] == PASS
    assert recovery["passed"] and not recovery["failed_gates"] and len(recovery["gates"]) == 23 and all(v is True for v in recovery["gates"].values())
    assert recovery["receipt_bytes"] == integrity["raw_receipt_bytes"] == 22592
    assert recovery["input_sha256"]["request"] == accepted["request_sha256"] and recovery["input_sha256"]["identity"] == meta(ref / "accepted-L8-expected-identity.json")["sha256"]
    assert all(integrity[k] is True for k in ["integrity_passed","hosted_helper_check_passed","exact_console_receipt_matches_artifact","request_driver_shell_match_frozen_packet","compile_ledger_exactly_matches","all_source_and_stdout_stderr_hashes_match","all_successful_olean_hashes_match"])
    assert integrity["zip_bytes"] == 1765350 and integrity["artifact_id"] == 15822532438
    assert integrity["zip_sha256"] == "958e7a730e309523a936edb0907fa626d48343dc8a66e4b668b2215d25dd1b20"
    assert integrity["audit_scope"] == "all_modules" and integrity["axiom_report_count"] == 68
    assert integrity["failed_modules"] == integrity["skipped_modules"] == []
    assert recorded["recovery_sha256"] == meta(ref / "accepted-L8-receipt-readback.json")["sha256"]
    assert recorded["integrity_sha256"] == meta(ref / "accepted-L8-artifact-integrity.json")["sha256"]
    checks["actual_L8_complete_3_module_68_allowed_reports_and_identity_matched"] = "PASS"
    checks["actual_L8_all_23_recovery_gates_and_complete_artifact_integrity"] = "PASS"

    construction = read(ref / "accepted-L8-construction.json")
    record, = construction["prefixes"]
    assert record["full_source_sha256"] == NEW and record["source_sha256"] == L_SOURCE and record["cut_end_byte_exclusive"] == 24661
    prefix = full.read_bytes()[:record["cut_end_byte_exclusive"]]
    assert hashlib.sha256(prefix).hexdigest() == record["original_prefix_sha256"]
    assert prefix.endswith(b"#check transposeIndex_no_fixed\n") and len(prefix.splitlines()) == 875
    rename = record["namespace_rename"]
    assert prefix.decode().count(rename["from"]) == 1
    reconstructed = construction["common_preamble_utf8"] + prefix.decode().replace(rename["from"], rename["to"], 1) + record["appended_suffix_utf8"]
    assert reconstructed == (ref / "PatternPrefixLReview.lean").read_text() and meta(ref / "PatternPrefixLReview.lean")["sha256"] == L_SOURCE
    assert record["theorems"] == signed_request["modules"][-1]["declarations"]
    assert [n.rsplit(".",1)[1] for n in record["theorems"]] == [n.rsplit(".",1)[1] for n in pattern["declarations"][:8]]
    assert set(record["theorems"]).isdisjoint(names)
    checks["L8_source_reconstructed_from_full_candidate_no_renamed_credit"] = "PASS"

    changes = {OLD:NEW, "PACKET_REVISION = 7":"PACKET_REVISION = 8",
               "Expected the isolated hosted bridge v7 request":"Expected the isolated hosted bridge v8 request"}
    assert read(packet / "review/update-map.json")["driver_exact_replacements"] == changes
    expected = (baseline / "run_hosted.py").read_text()
    for before, after in changes.items():
        assert expected.count(before) == 1
        expected = expected.replace(before, after, 1)
    assert (packet / "run_hosted.py").read_text() == expected
    for filename in ["run_hosted.sh", "reference/pinned-statement.lean", "reference/lake-manifest.json"]:
        assert (packet / filename).read_bytes() == (baseline / filename).read_bytes()
    assert driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180 and driver.MODULE_SECONDS[pattern["name"]] == 900
    assert "--memory 6g --cpus 2" in (packet / "run_hosted.sh").read_text()
    assert driver.RESERVE_BYTES == 512 * 1024 * 1024
    checks["whole_runtime_only_three_metadata_changes_same_strict_gates_and_caps"] = "PASS"

    workflow = (packet / "replay.yml").read_text()
    assert workflow == (baseline / "replay.yml").read_text().replace(baseline.name, packet.name)
    parsed = yaml.load(workflow, Loader=yaml.BaseLoader)
    assert parsed["on"]["push"]["branches"] == [request["publication"]["branch"]]
    remote = request["publication"]["remote_packet"]
    expected_paths = [request["publication"]["workflow_path"]]
    expected_paths += [remote + "/" + n for n in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]]
    expected_paths += [remote + "/" + m["source"] for m in modules]
    expected_paths += [remote + "/reference/" + n for n in ["pinned-statement.lean", "lake-manifest.json"]]
    assert parsed["on"]["push"]["paths"] == expected_paths and len(expected_paths) == 18
    assert parsed["name"] == "C3333 independent Lean bridges" and parsed["permissions"] == {"contents":"read"}
    checks["workflow_only_packet_paths_changed_same_owned_name_group_and_finalizer"] = "PASS"

    provenance = read(packet / "source-provenance.json")
    files = [f for f in packet.rglob("*") if f.is_file()]
    excluded = {"source-provenance.json", "STATIC_REVIEW.json", "MANIFEST.json"}
    assert set(provenance["packet_inputs"]) == {str(f.relative_to(packet)) for f in files} - excluded
    for name, details in provenance["packet_inputs"].items():
        assert meta(packet / name) == details
    for row in provenance["protected_workspace_files"]:
        assert meta(root / row["path"]) == {k:row[k] for k in ["bytes", "sha256"]}
    for folder, expected_sha in [(baseline, BASE_MANIFEST), (source_packet, SOURCE_MANIFEST),
            (root / "c3333-pattern-prefix-diagnostic-v6", "22a7576cdf55a3ce35ceaf3d9505f023f7c32481e81a2d9fda4fb85765817038"),
            (root / "hosted-lean-pattern-symbolic-prefix-v2", "500a38b46d69eabc4aa0db252962413efe9a285d7d41004af856fca7db6372c9")]:
        assert manifest_check(folder)["sha256"] == expected_sha
    assert meta(ref / "pattern-v7-MANIFEST.json")["sha256"] == SOURCE_MANIFEST
    assert all(f.suffix not in {".zip",".gz"} and re.search(rb"Automation_[0-9a-f]{32}", f.read_bytes()) is None for f in files)
    checks["immutable_inputs_frozen_manifests_and_text_only_inventory"] = "PASS"
    result = {"status":"BRIDGES_V8_FOCUSED_STATIC_PASS_FULL_PATTERN_UNCOMPILED", "packet_revision":8,
              "module_count":12, "theorem_count":191, "dependency_theorem_count":53, "new_theorem_count":138,
              "previously_checked_exact_module_count":11, "previously_checked_exact_report_count":165,
              "reports_pending_full_pattern":26, "diagnostic_report_credit":0, "accepted_L8_reports":68,
              "request_sha256":meta(packet / "helper-request.json")["sha256"],
              "driver_sha256":meta(packet / "run_hosted.py")["sha256"], "workflow_sha256":meta(packet / "replay.yml")["sha256"],
              "checks":checks, "manifest_checked":manifest_check(packet) if args.check_manifest else None,
              "lean_executed":False, "kernel_checked":False, "controls_rerun":False, "hosted_jobs_started":0,
              "official_checked":False, "full_root_accepted":False, "publication_ready":False}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
