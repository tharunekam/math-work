#!/usr/bin/env python3
"""Offline integrity checks only; no Lean, network, Git writes or hosted launch."""
from __future__ import annotations
import argparse
import ast
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml

sys.dont_write_bytecode = True
NAMES = ["Geometry35", "Sinz35", "Encoding35", "Component35Review",
         "Projection35Review", "RegionEncoding35Review", "ConcreteCatalog35Review",
         "CounterGates35Review", "PhysicalSymmetry35Review", "BudgetNormalization35Review",
         "PhysicalBudgetNormalization35Review", "PatternNormalization35Review"]
COUNTS = [23, 7, 7, 3, 8, 5, 11, 6, 37, 42, 16, 24]
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
REMOTE = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v3"
WORKFLOW = ".github/workflows/c3333-independent-bridges.yml"
PRIOR_RECEIPT_SHA = "01ba7a25c60f2d254f82a4d0d329ffd3f8dbe1931fca8aaf71bf0f1265416a40"
PRIOR_HEAD = "a965ee1ac49aedfb53bac1c8cfe30328cd0778f1"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def manifest_check(folder):
    data = json.loads((folder / "MANIFEST.json").read_text())
    rows = data["files"]
    assert len({r["path"] for r in rows}) == len(rows)
    expected = set()
    for row in rows:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        # This frozen author's manifest uses workspace-relative paths.
        if folder.name == "c3333-concrete-encoding-review":
            assert rel.parts[0] == folder.name
            rel = Path(*rel.parts[1:])
        expected.add(rel.as_posix())
        path = folder / rel
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == row["bytes"] and sha(path) == row["sha256"], str(path)
    actual = {p.relative_to(folder).as_posix() for p in folder.rglob("*") if p.is_file()}
    assert actual == expected | {"MANIFEST.json"}
    return {"sha256": sha(folder / "MANIFEST.json"), "bound_files": len(rows),
            "bound_bytes": sum(r["bytes"] for r in rows)}


def functions(path):
    source = path.read_text()
    return {node.name: ast.get_source_segment(source, node)
            for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    packet = args.packet.resolve()
    workspace = packet.parent
    previous = workspace / "hosted-lean-review-v4"
    bridge_v1 = workspace / "hosted-lean-bridges-v1"
    bridge_v2 = workspace / "hosted-lean-bridges-v2"
    checks = {}
    for path in packet.rglob("*.py"):
        ast.parse(path.read_text(), filename=str(path))
    for path in packet.rglob("*.json"):
        json.loads(path.read_text())
    subprocess.run(["bash", "-n", str(packet / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("bridge_static_driver", packet / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(packet)
    assert driver.MODULES == NAMES
    assert [len(m["declarations"]) for m in request["modules"]] == COUNTS
    assert request["packet_kind"] == "hosted_lean_bridges" and request["packet_revision"] == 3
    assert request["new_theorem_count"] == sum(COUNTS[6:]) == 136
    assert request["dependency_theorem_count"] == sum(COUNTS[:6]) == 53
    assert request["total_theorem_count"] == sum(COUNTS) == 189
    assert request["external_counter_network_is_lean_module"] is False
    assert request["new_modules_kernel_checked"] is False and request["hosted_job_started"] is False
    assert driver.ORIGINAL_MODULES == NAMES[:3]
    assert driver.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    checks["exact_12_modules_189_reports_136_new_53_dependencies"] = "PASS"
    checks["explicit_three_original_source_authentication"] = "PASS"
    checks["source_hash_sizes_policy_and_strict_axiom_set"] = "PASS"
    loaded = {"Mathlib", driver.STATEMENT_MODULE}
    all_names = []
    for index, module in enumerate(request["modules"]):
        path = packet / module["source"]
        code = driver.lean_code(path.read_text())
        imports = re.findall(r"^import\s+(\S+)\s*$", code, re.M)
        assert imports == module["imports"] == driver.MODULE_IMPORTS[module["name"]]
        assert module["local_imports"] == [name for name in imports if name in NAMES]
        assert set(imports) <= loaded, (module["name"], imports)
        loaded.add(module["name"])
        opening = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
        stack = []
        for char in code:
            if char in opening:
                stack.append(opening[char])
            elif char in opening.values():
                assert stack and stack.pop() == char
        assert not stack
        original = workspace / module["local_review_source"]
        assert path.read_bytes() == original.read_bytes()
        expected_status = ("previously_compiled_in_exact_v4_hosted_run" if index < 6 else
                           "corrected_after_actual_bridge_v2_failure_uncompiled" if 6 <= index <= 9 else
                           "prepared_uncompiled")
        assert module["source_status"] == expected_status
        if index >= 6:
            assert sha(workspace / module["local_review_manifest"]) == module["local_review_manifest_sha256"]
            namespaces, prints = [], []
            for line in code.splitlines():
                line = line.strip()
                opened = re.fullmatch(r"namespace\s+(\S+)", line)
                if opened:
                    namespaces.append(opened.group(1))
                elif re.fullmatch(r"end(?:\s+\S+)?", line):
                    namespaces.pop()
                report = re.fullmatch(r"#print axioms\s+(\S+)", line)
                if report:
                    name = report.group(1)
                    prints.append(name if name.startswith("Packing35.") else ".".join(namespaces + [name]))
            assert prints == module["declarations"], module["name"]
        all_names.extend(module["declarations"])
    assert len(all_names) == len(set(all_names)) == 189
    audit = driver.audit_source(request)
    assert audit == (packet / "review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^import (\S+)$", audit, re.M) == NAMES
    assert re.findall(r"^#check (\S+)$", audit, re.M) == all_names
    assert re.findall(r"^#print axioms (\S+)$", audit, re.M) == all_names
    checks["frozen_source_equality_topological_imports_and_axiom_prints"] = "PASS"
    checks["generated_exact_12_import_189_pair_audit"] = "PASS"
    prior_request = json.loads((packet / "reference/prior-v4-helper-request.json").read_text())
    receipt_path = packet / "reference/prior-v4-research-helper-receipt.json"
    assert receipt_path.stat().st_size == 23547 and sha(receipt_path) == PRIOR_RECEIPT_SHA
    prior = json.loads(receipt_path.read_text())
    prior_names = [n for m in prior_request["modules"] for n in m["declarations"]]
    assert prior["pins"] == prior_request["pins"] == driver.PINS
    assert prior["request_sha256"] == sha(packet / "reference/prior-v4-helper-request.json")
    assert prior["source_sha256"] == {m["name"]: m["sha256"] for m in prior_request["modules"]}
    assert prior["evidence_commit"] == PRIOR_HEAD
    assert prior["module_count"] == 10 and prior["theorem_count"] == 69
    assert set(prior["axioms"]) == set(prior_names) and len(prior_names) == 69
    assert all(set(v) <= driver.ALLOWED_AXIOMS for v in prior["axioms"].values())
    assert all(prior[k] is True for k in ["kernel_compile_success", "axioms_allowed", "pinned_inputs_verified", "helper_check_passed"])
    assert all(prior[k] is False for k in ["official_checked", "full_root_accepted", "publication_ready"])
    ledger = prior["compile_ledger"]
    assert ledger["all_modules_compiled"] is True and ledger["audit"]["kernel_compile_success"] is True
    assert [r["module"] for r in ledger["modules"]] == [m["name"] for m in prior_request["modules"]]
    assert all(r["kernel_compile_success"] is True and r["source_sha256"] == prior["source_sha256"][r["module"]] for r in ledger["modules"])
    for module in request["modules"][:6]:
        assert module["sha256"] == prior["source_sha256"][module["name"]]
        assert set(module["declarations"]) <= set(prior["axioms"])
    for name, identity in [("prior-v4-run.json", 47249685853), ("prior-v4-job.json", 144761923408)]:
        record = json.loads((packet / "reference" / name).read_text())
        assert record["id"] == identity and record["head_sha"] == PRIOR_HEAD
        assert record["status"] == "completed" and record["conclusion"] == "success"
    checks["actual_previous_v4_receipt_exact_pins_sources_and_69_reports"] = "PASS"
    assert (packet / "run_hosted.sh").read_bytes() == (previous / "run_hosted.sh").read_bytes()
    before, after = functions(bridge_v2 / "run_hosted.py"), functions(packet / "run_hosted.py")
    expected_driver = (bridge_v2 / "run_hosted.py").read_text()
    v2_request = json.loads((packet / "reference/prior-bridge-v2-helper-request.json").read_text())
    v2_by_name = {m["name"]: m for m in v2_request["modules"]}
    repaired_names = NAMES[6:10]
    for module in request["modules"]:
        old_module = v2_by_name[module["name"]]
        old_source = bridge_v2 / old_module["source"]
        new_source = packet / module["source"]
        if module["name"] in repaired_names:
            assert module["sha256"] != old_module["sha256"]
            assert module["previous_source_sha256"] == old_module["sha256"]
            assert expected_driver.count(old_module["sha256"]) == 1
            expected_driver = expected_driver.replace(old_module["sha256"], module["sha256"])
            headers = lambda source: re.findall(r"^theorem[\s\S]*?:=", driver.lean_code(source.read_text()), re.M)
            assert headers(old_source) == headers(new_source)
            assert len(headers(new_source)) == len(module["declarations"])
        else:
            assert old_source.read_bytes() == new_source.read_bytes()
        assert module["declarations"] == old_module["declarations"]
        assert module["imports"] == old_module["imports"]
        assert module["local_imports"] == old_module["local_imports"]
    expected_driver = expected_driver.replace("PACKET_REVISION = 2", "PACKET_REVISION = 3")
    expected_driver = expected_driver.replace("Expected the isolated hosted bridge v2 request", "Expected the isolated hosted bridge v3 request")
    assert expected_driver == (packet / "run_hosted.py").read_text()
    changed = [name for name in before if before[name] != after[name]]
    assert changed == ["request"] and set(after) == set(before)
    assert after["request"] == before["request"].replace("hosted bridge v2 request", "hosted bridge v3 request")
    for name in ["compile_one", "skipped_module", "module_results", "compile_helpers", "audit_source", "summarize"]:
        assert before[name] == after[name], name
    assert after["compile_one"] == functions(previous / "run_hosted.py")["compile_one"]
    assert 'module_deadline = deadline - AUDIT_SECONDS' in after["compile_helpers"]
    assert 'module_results(args.lean, data["modules"], packet, output, env, module_deadline)' in after["compile_helpers"]
    assert 'env, AUDIT_SECONDS, deadline)' in after["compile_helpers"]
    assert 'if not ledger["all_modules_compiled"] or not ledger["audit"]["kernel_compile_success"]:' in after["compile_helpers"]
    assert 'audit.write_text(audit_source({"modules": audit_modules}))' in after["compile_helpers"]
    checks["only_four_source_hashes_revision_and_error_label_changed_in_driver"] = "PASS"
    checks["all_scheduling_audit_receipt_and_acceptance_functions_byte_identical_v2"] = "PASS"
    failure_path = packet / "reference/prior-bridge-v2-failure-receipt.json"
    assert failure_path.stat().st_size == 101923
    assert sha(failure_path) == "140b2bf45054b89b6cb3cf695785d29fe5bd50a6f9818c32145935b58135214e"
    failure = json.loads(failure_path.read_text())
    assert failure["pins"] == driver.PINS and failure["evidence_commit"] == "52c8169a6a2179a7942c6aac32ac6b0111738bde"
    assert failure["request_sha256"] == sha(packet / "reference/prior-bridge-v2-helper-request.json")
    assert failure["source_sha256"] == {m["name"]:m["sha256"] for m in v2_request["modules"]}
    assert all(failure[k] is False for k in ["kernel_compile_success","axioms_allowed","helper_check_passed","official_checked","full_root_accepted","publication_ready"])
    assert failure["pinned_inputs_verified"] is True and failure["exit_code"] != 0
    failed_ledger = failure["compile_ledger"]
    failed_rows = failed_ledger["modules"]
    assert [r["module"] for r in failed_rows] == NAMES
    assert all(r["kernel_compile_success"] is True for r in failed_rows[:6])
    assert all(r["kernel_compile_success"] is False and r["scheduler_action"] == "compile" and r["compiler_errors"] for r in failed_rows[6:10])
    assert all(r["kernel_compile_success"] is False and r["scheduler_action"] == "skip" and r["command"] == [] and r["exit_code"] == 125 for r in failed_rows[10:])
    assert failure["diagnostic_compiled_modules"] == NAMES[:6]
    assert failure["diagnostic_failed_modules"] == repaired_names
    assert failure["diagnostic_skipped_modules"] == NAMES[10:]
    assert failure["diagnostic_audit_scope"] == failed_ledger["audit_scope"] == "successful_modules_only"
    assert failed_ledger["all_modules_compiled"] is False and failed_ledger["audit"]["kernel_compile_success"] is True
    dependency_names = [n for m in request["modules"][:6] for n in m["declarations"]]
    assert failure["observed_axiom_report_count"] == 53
    assert set(failure["axioms"]) == set(dependency_names)
    assert all(set(v) <= driver.ALLOWED_AXIOMS for v in failure["axioms"].values())
    assert set(failure["missing_axiom_reports"]) == set(all_names) - set(dependency_names)
    identity = json.loads((packet / "reference/prior-bridge-v2-failure-identity.json").read_text())
    assert identity["audit_module"] == "A214294IndependentHelperAudit" and identity["run_id"] == 47255646826
    for name, expected_id in [("prior-bridge-v2-failure-run.json",47255646826),("prior-bridge-v2-failure-job.json",144782132065)]:
        record = json.loads((packet / "reference" / name).read_text())
        assert record["id"] == expected_id and record["head_sha"] == failure["evidence_commit"]
        assert record["status"] == "completed" and record["conclusion"] == "failure"
    artifact = json.loads((packet / "reference/prior-bridge-v2-artifact-integrity.json").read_text())
    assert artifact["integrity_passed"] is True and artifact["run_id"] == 47255646826
    assert artifact["raw_receipt_sha256"] == sha(failure_path)
    assert artifact["zip_sha256"] == "eb1f5e5b7928d6a9e35b0bcf67d784312ba6054c1c650f792bce1ec81ddae26a"
    assert artifact["zip_bytes"] == 1055982
    checks["genuine_failed_v2_receipt_exact_sources_53_partial_reports_and_false_result"] = "PASS"
    checks["four_repaired_sources_preserve_all_189_theorem_headers_and_imports"] = "PASS"
    checks["actual_v2_continuation_dependency_skips_and_partial_audit_observed"] = "PASS"
    checks["corrected_audit_identity_and_prior_artifact_integrity_evidence"] = "PASS"
    assert driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180
    assert driver.RESERVE_BYTES == 512 * 1024 * 1024
    assert list(driver.MODULE_SECONDS.values()) == [480,480,480,300,300,300,300,120,300,900,180,900]
    checks["proven_shell_compile_primitives_and_axiom_pin_predicates_unchanged"] = "PASS"
    checks["1320_module_budget_plus_180_audit_within_1500_seconds"] = "PASS"
    workflow = yaml.load((packet / "replay.yml").read_text(), Loader=yaml.BaseLoader)
    old_workflow = yaml.load((previous / "replay.yml").read_text(), Loader=yaml.BaseLoader)
    expected_paths = [WORKFLOW] + [REMOTE + "/" + n for n in ["run_hosted.py", "run_hosted.sh", "helper-request.json"]] + [REMOTE + "/" + m["source"] for m in request["modules"]] + [REMOTE + "/reference/" + n for n in ["pinned-statement.lean", "lake-manifest.json"]]
    assert set(workflow["on"]) == {"push"} and workflow["on"]["push"]["branches"] == [BRANCH]
    assert workflow["on"]["push"]["paths"] == expected_paths and len(expected_paths) == 18
    assert workflow["permissions"] == {"contents": "read"}
    assert workflow["concurrency"] == {"group": "c3333-independent-bridges-53e3f53c6189", "cancel-in-progress": "false"}
    job = workflow["jobs"]["helpers"]
    old_job = old_workflow["jobs"]["helpers"]
    assert job["if"] == "github.repository == 'tharunekam/math-work' && github.ref == 'refs/heads/" + BRANCH + "'"
    assert job["env"]["PACKET"] == REMOTE
    finalizer = lambda j: next(s["run"] for s in j["steps"] if s["name"] == "Finalize a fail-closed helper receipt")
    assert finalizer(job) == finalizer(old_job)
    embedded = finalizer(job).split("<<'PY'\n", 1)[1]
    assert embedded.endswith("PY\n")
    ast.parse(embedded[:-3])
    normalized = json.loads(json.dumps(workflow))
    normalized["name"] = old_workflow["name"]
    normalized["on"]["push"]["paths"] = old_workflow["on"]["push"]["paths"]
    normalized["concurrency"] = old_workflow["concurrency"]
    normalized_job = normalized["jobs"]["helpers"]
    normalized_job["env"]["PACKET"] = old_job["env"]["PACKET"]
    normalized_job["steps"][1]["with"]["sparse-checkout"] = old_job["steps"][1]["with"]["sparse-checkout"]
    normalized_job["steps"][2]["name"] = old_job["steps"][2]["name"]
    normalized_job["steps"][-1]["with"]["name"] = old_job["steps"][-1]["with"]["name"]
    assert normalized == old_workflow
    assert sum(int(s["timeout-minutes"]) for s in job["steps"]) == 76 < int(job["timeout-minutes"]) == 80
    checks["exact_branch_new_prefix_18_paths_and_pinned_actions"] = "PASS"
    checks["workflow_changes_limited_to_identity_paths_labels"] = "PASS"
    checks["finalizer_byte_identical_and_always_upload_preserved"] = "PASS"
    controls = json.loads((packet / "reference/prior-bridge-v2-receipt-console-controls.json").read_text())
    assert controls["workflow_sha256"] == sha(bridge_v2 / "replay.yml")
    assert controls["receipt_driver_sha256"] == sha(bridge_v2 / "run_hosted.py")
    assert controls["control_script_sha256"] == sha(packet / "reference/prior-bridge-v2-check_receipt_console.py")
    assert controls["finalizer_run_sha256"] == hashlib.sha256(finalizer(job).encode()).hexdigest()
    assert len(controls["cases"]) == 2
    assert [r["observed_exit_code"] for r in controls["cases"]] == [125,37]
    assert all(r["byte_exact_round_trip"] and r["base64_line_count"] == 1 and r["helper_check_passed"] is False for r in controls["cases"])
    old_controls = json.loads((packet / "reference/prior-v4-receipt-console-controls.json").read_text())
    assert old_controls["finalizer_run_sha256"] == controls["finalizer_run_sha256"] and len(old_controls["cases"]) == 6
    scheduler = json.loads((packet / "reference/prior-bridge-v2-diagnostic-scheduler-controls.json").read_text())
    assert scheduler["driver_sha256"] == sha(bridge_v2 / "run_hosted.py")
    assert scheduler["request_sha256"] == sha(bridge_v2 / "helper-request.json")
    assert scheduler["control_script_sha256"] == sha(packet / "reference/prior-bridge-v2-check_diagnostic_scheduler.py")
    assert len(scheduler["cases"]) == 5
    assert [case["partial_audit_requested_reports"] for case in scheduler["cases"]] == [178,112,45,0,0]
    assert scheduler["real_lean_invocations"] == scheduler["proof_receipts_created"] == 0
    assert all(case["all_twelve_rows_recorded"] and case["dependency_closure_preserved"] and case["incomplete_source_pass"] for case in scheduler["cases"])
    checks["prior_finalizer_and_scheduler_controls_retained_not_rerun"] = "PASS"

    provenance = json.loads((packet / "source-provenance.json").read_text())
    for name, row in provenance["offline_review_references"].items():
        path = packet / name
        assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"], name
    for row in provenance["protected_workspace_manifests"]:
        path = workspace / row["path"]
        assert sha(path) == row["sha256"] and path.stat().st_size == row["bytes"], row["path"]
    manifest_check(previous)
    manifest_check(bridge_v1)
    manifest_check(bridge_v2)
    manifest_check(workspace / "c3333-concrete-encoding-review")
    for module in request["modules"][6:]:
        manifest_check((workspace / module["local_review_manifest"]).parent)
    checks["all_reference_bindings_and_frozen_source_packets_unchanged"] = "PASS"
    for path in packet.rglob("*"):
        if path.is_file():
            assert re.search(rb"Automation_[0-9a-f]{32}", path.read_bytes()) is None
    checks["public_packet_privacy_guard"] = "PASS"
    manifest = manifest_check(packet) if args.check_manifest else None
    result = {"status": "OFFLINE_BRIDGE_PACKET_CHECKS_PASSED_NEW_MODULES_UNCOMPILED",
              "checked_utc": datetime.now(timezone.utc).isoformat(),
              "packet_kind": "hosted_lean_bridges", "packet_revision": 3,
              "module_count": 12, "theorem_count": 189, "new_theorem_count": 136,
              "dependency_theorem_count": 53, "request_sha256": sha(packet / "helper-request.json"),
              "driver_sha256": sha(packet / "run_hosted.py"), "shell_sha256": sha(packet / "run_hosted.sh"),
              "workflow_sha256": sha(packet / "replay.yml"), "checks": checks,
              "prior_v4_receipt_sha256": PRIOR_RECEIPT_SHA,
              "prior_v4_exact_receipt_validated": True,
              "prior_bridge_v2_failure_receipt_validated": True,
              "prior_controls_reused_without_execution": True,
              "diagnostic_continuation_only_no_partial_acceptance": True,
              "new_modules_kernel_checked": False, "lean_executed_during_preparation": False,
              "network_requests": 0, "git_writes": 0, "hosted_jobs_started": 0,
              "official_checked": False, "full_root_accepted": False,
              "publication_ready": False, "manifest_checked": manifest,
              "scope": "Static packet integrity and exact V2 runtime preservation; repaired sources and two dependent modules still need the actual bounded hosted Lean run."}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
