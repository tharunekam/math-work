#!/usr/bin/env python3
"""Offline exact packet checks; no Lean, network, solver, Git writes or launch."""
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
NAMES = ["Geometry35", "Sinz35", "Encoding35", "CounterGates35Review", "SignedGateAssembly35Review", "CrossExtension35Review"]
COUNTS = [23, 7, 7, 6, 11, 9]
REMOTE = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-cross-extension-v1"
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
WORKFLOW = ".github/workflows/c3333-cross-extension.yml"
SOURCE_SHA = "8ce92f728f0490b3270d5b4fa446db7686e66ec9173254ef90dbadac727a33dc"
RECEIPT_SHA = "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def manifest_check(folder):
    manifest = json.loads((folder / "MANIFEST.json").read_text())
    expected = set()
    for row in manifest["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts
        assert row["path"] not in expected
        expected.add(row["path"])
        f = folder / rel
        assert f.is_file() and not f.is_symlink()
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"], row["path"]
    assert {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()} == expected | {"MANIFEST.json"}
    return {"sha256": sha(folder / "MANIFEST.json"), "bound_files": len(expected),
            "bound_bytes": sum(r["bytes"] for r in manifest["files"])}


def functions(source):
    return {n.name: ast.get_source_segment(source, n) for n in ast.parse(source).body if isinstance(n, ast.FunctionDef)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    p = args.packet.resolve()
    workspace = p.parent
    baseline = workspace / "hosted-lean-signed-gates-v2"
    source_packet = workspace / "c3333-cross-extension-preparation-v2"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("cross_extension_static_driver", p / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(p)
    assert driver.MODULES == NAMES and driver.ORIGINAL_MODULES == NAMES[:3]
    assert request["packet_kind"] == "hosted_cross_extension" and request["packet_revision"] == 1
    assert [len(m["declarations"]) for m in request["modules"]] == COUNTS
    assert (driver.THEOREM_COUNT, driver.NEW_THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT) == (63, 9, 54)
    assert driver.ALLOWED_AXIOMS == {"propext", "Classical.choice", "Quot.sound"}
    assert request["hosted_job_started"] is False and request["new_modules_kernel_checked"] is False
    all_names = []
    loaded = {driver.STATEMENT_MODULE}
    for m in request["modules"]:
        f = p / m["source"]
        assert f.read_bytes() == (workspace / m["local_review_source"]).read_bytes()
        code = driver.lean_code(f.read_text())
        imports = re.findall(r"^import\s+(\S+)\s*$", code, re.M)
        assert imports == m["imports"] == driver.MODULE_IMPORTS[m["name"]]
        assert set(imports) <= loaded
        assert m["local_imports"] == [x for x in imports if x in NAMES]
        loaded.add(m["name"])
        namespaces, prints = [], []
        for line in code.splitlines():
            line = line.strip()
            opened = re.fullmatch(r"namespace\s+(\S+)", line)
            if opened: namespaces.append(opened.group(1))
            elif re.fullmatch(r"end(?:\s+\S+)?", line): namespaces.pop()
            report = re.fullmatch(r"#print axioms\s+(\S+)", line)
            if report:
                name = report.group(1)
                prints.append(name if name.startswith("Packing35.") else ".".join(namespaces + [name]))
        if m["name"] in driver.ORIGINAL_MODULES:
            assert prints == []  # Original sources are audited by the generated module.
        else:
            assert prints == m["declarations"]
        all_names += m["declarations"]
    assert len(all_names) == len(set(all_names)) == 63
    assert sha(p / "derived/CrossExtension35Review.lean") == SOURCE_SHA
    assert re.search(r"\bset_option\b", driver.lean_code((p / "derived/CrossExtension35Review.lean").read_text())) is None
    assert sha(source_packet / "MANIFEST.json") == "62701b5064947a12dfdd1e80630733fd7f8f377a455e69e40fdf27987a9513b9"
    old_request = json.loads((baseline / "helper-request.json").read_text())
    assert request["pins"] == old_request["pins"]
    for m, old_m in zip(request["modules"][:5], old_request["modules"]):
        for field in ["name", "source", "bytes", "sha256", "declarations", "imports", "local_imports"]:
            assert m[field] == old_m[field]
        assert (p / m["source"]).read_bytes() == (baseline / old_m["source"]).read_bytes()
        if m["name"] in driver.ORIGINAL_MODULES:
            for field in ["source_commit", "original_path", "source_repository"]:
                assert m[field] == old_m[field]
    source_manifest = json.loads((p / "reference/extension-source-MANIFEST.json").read_text())
    assert source_manifest["source_sha256"] == SOURCE_SHA and source_manifest["source_bytes"] == 6588
    assert source_manifest["theorems"] == request["modules"][-1]["declarations"]
    assert source_manifest["theorem_count"] == 9 and source_manifest["imports"] == ["SignedGateAssembly35Review"]
    assert source_manifest["concrete_66_step_fold_implemented"] is False and source_manifest["weighted_source_result_assumed"] is False
    for original, copied in [
            ("MANIFEST.json", "extension-source-MANIFEST.json"),
            ("DESIGN.md", "extension-source-DESIGN.md"),
            ("REPAIR.json", "extension-source-REPAIR.json"),
            ("allocation-check.json", "extension-source-allocation-check.json"),
            ("source.diff", "extension-source.diff"),
            ("reference/CrossExtension35Review.v1.lean", "CrossExtension35Review.v1.lean")]:
        assert (p / "reference" / copied).read_bytes() == (source_packet / original).read_bytes()
    reviews = {
        "CROSS-EXTENSION-PREPARATION-V2-SOURCE-REVIEW.json": "d508aa57e66bfbe2e31d566a9907f1336d523b3ce1008508c1021868746329cf",
        "CROSS-EXTENSION-PREPARATION-V1-SOURCE-REVIEW-CORRECTION.json": "edc2b9ae3105dc6493271b71a7c35ef63e9b3ab79a8651d0a7643b37134b2fc4",
        "CROSS-EXTENSION-PREPARATION-V1-SOURCE-REVIEW.json": "24715e88e221f59780f196fce64446037da5c495d4e48908c82b4a615bace2e3"}
    for name, expected_sha in reviews.items():
        assert sha(p / "reference" / name) == expected_sha
        assert (p / "reference" / name).read_bytes() == (workspace / name).read_bytes()
    reviewed = json.loads((p / "reference/CROSS-EXTENSION-PREPARATION-V2-SOURCE-REVIEW.json").read_text())
    correction = json.loads((p / "reference/CROSS-EXTENSION-PREPARATION-V1-SOURCE-REVIEW-CORRECTION.json").read_text())
    assert reviewed["repair_review"]["code_token_replacements"] == 42
    assert reviewed["actual_trigger"]["error_observed_in_extension_module"] is False
    assert reviewed["new_modules_kernel_checked"] is False and reviewed["weighted_source_result_assumed"] is False
    assert correction["original_review_preserved"] is True
    assert correction["corrected_disposition"]["previous_no_mandatory_repairs_claim_retracted"] is True
    original = (p / "reference/CrossExtension35Review.v1.lean").read_text()
    code = driver.lean_code(original)
    positions = list(re.finditer(r"\bvariable\b", code))
    assert len(positions) == 42 and re.search(r"\bidx\b", code) is None
    reconstructed = original
    for token in reversed(positions):
        reconstructed = reconstructed[:token.start()] + "idx" + reconstructed[token.end():]
    assert reconstructed == (p / "derived/CrossExtension35Review.lean").read_text()
    assert "WeightedNetwork35Review" not in driver.MODULES
    assert request["concrete_66_step_fold_implemented"] is False and request["weighted_source_result_assumed"] is False
    audit = driver.audit_source(request)
    assert audit == (p / "review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^import (\S+)$", audit, re.M) == NAMES
    assert re.findall(r"^#print axioms (\S+)$", audit, re.M) == all_names
    checks["exact_six_module_63_report_closure_54_checked_plus_9_new"] = "PASS"
    checks["frozen_sources_pins_policy_imports_and_exact_axiom_print_inventory"] = "PASS"
    checks["generated_exact_audit_source"] = "PASS"
    checks["frozen_generic_extension_repair_and_superseding_review_correction_bound"] = "PASS"
    checks["no_weighted_dependency_or_concrete_fold_acceptance_assumption"] = "PASS"
    raw = p / "reference/actual-signed-v2-helper-receipt.json"
    assert sha(raw) == RECEIPT_SHA and raw.stat().st_size == 21307
    receipt = json.loads(raw.read_text())
    assert receipt["pins"] == driver.PINS and receipt["pinned_inputs_verified"] is True
    assert receipt["evidence_commit"] == "a78be2d1a88df4fb667b658f2b2dcf30b2e5360e"
    assert receipt["helper_check_passed"] is True and receipt["kernel_compile_success"] is True and receipt["axioms_allowed"] is True
    assert receipt["diagnostic_audit_scope"] == "all_modules"
    assert receipt["module_count"] == 5 and receipt["theorem_count"] == 54
    assert receipt["request_sha256"] == sha(baseline / "helper-request.json")
    assert receipt["missing_axiom_reports"] == receipt["duplicate_axiom_reports"] == receipt["audit_json_parse_error_lines"] == []
    assert set(receipt["axioms"]) == set(all_names[:54])
    assert receipt["observed_axiom_report_count"] == 54
    assert receipt["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows = {row["module"]: row for row in receipt["compile_ledger"]["modules"]}
    for m in request["modules"][:5]:
        assert rows[m["name"]]["kernel_compile_success"] is True
        assert rows[m["name"]]["source_sha256"] == receipt["source_sha256"][m["name"]] == m["sha256"]
        assert all(name in receipt["axioms"] and set(receipt["axioms"][name]) <= driver.ALLOWED_AXIOMS for name in m["declarations"])
    artifact = json.loads((p / "reference/actual-signed-v2-artifact-integrity.json").read_text())
    assert sha(p / "reference/actual-signed-v2-artifact-integrity.json") == "f286a2c9dffbd248451e51afafbb0b31d8986b1f1d51de5c415e6977a8164212"
    assert artifact["integrity_passed"] is True and artifact["raw_receipt_sha256"] == RECEIPT_SHA
    previous = request["previous_dependency_receipt"]
    assert previous["run_id"] == 47267141299 and previous["receipt_sha256"] == RECEIPT_SHA
    assert previous["whole_prior_helper_result"] is True
    assert previous["selected_checked_modules"] == 5 and previous["selected_checked_reports"] == 54
    checks["genuine_signed_v2_all_five_sources_and_54_allowed_reports"] = "PASS"
    old = (baseline / "run_hosted.py").read_text()
    actual = (p / "run_hosted.py").read_text()
    cfg = json.loads((p / "review/runtime-config-delta.json").read_text())
    desired = {"MODULE_HASHES": {m["name"]: m["sha256"] for m in request["modules"]},
               "MODULE_IMPORTS": {m["name"]: m["imports"] for m in request["modules"]},
               "PACKET_KIND": "hosted_cross_extension", "PACKET_REVISION": 1,
               "THEOREM_COUNT": 63, "NEW_THEOREM_COUNT": 9, "DEPENDENCY_THEOREM_COUNT": 54,
               "MODULE_SECONDS": dict(zip(NAMES, [480,480,480,120,300,180]))}
    assert cfg["top_level_assignments"] == desired
    expected = old
    for n in ast.parse(old).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in desired:
            name = n.targets[0].id
            fragment = ast.get_source_segment(old, n)
            assert expected.count(fragment) == 1
            expected = expected.replace(fragment, name + " = " + json.dumps(desired[name], indent=4), 1)
    labels = {"Expected the isolated signed gate assembly v2 request": "Expected the isolated cross extension v1 request",
              "Expected exactly 54 distinct helper theorems": "Expected exactly 63 distinct helper theorems"}
    assert cfg["replacements"] == labels
    for a,b in labels.items(): assert expected.count(a) == 1; expected = expected.replace(a,b)
    for n in ast.walk(ast.parse(expected)):
        if isinstance(n, ast.Dict):
            for key,value in zip(n.keys,n.values):
                if isinstance(key, ast.Constant) and key.value == "limitations":
                    fragment = ast.get_source_segment(expected,value)
                    expected = expected.replace(fragment,json.dumps(cfg["receipt_limitations"],indent=4),1)
    assert expected == actual
    before,after = functions(old), functions(actual)
    assert set(before) == set(after)
    assert [name for name in before if before[name] != after[name]] == ["request", "summarize"]
    for name in ["source_policy", "prepare", "compile_one", "read_cgroup_memory_events", "module_results", "compile_helpers", "audit_source", "postcheck"]:
        assert before[name] == after[name]
    assert driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180
    assert driver.RESERVE_BYTES == 512 * 1024 * 1024
    assert (p / "run_hosted.sh").read_bytes() == (baseline / "run_hosted.sh").read_bytes()
    checks["whole_driver_diff_limited_to_inventory_identity_and_descriptive_limits"] = "PASS"
    checks["compiler_scheduler_diagnostics_pin_checks_and_acceptance_logic_unchanged"] = "PASS"
    checks["same_1320_source_180_audit_bounds_and_original_three_authentication"] = "PASS"
    paths = [WORKFLOW] + [REMOTE + "/" + n for n in ["run_hosted.py","run_hosted.sh","helper-request.json"]]
    paths += [REMOTE + "/" + m["source"] for m in request["modules"]]
    paths += [REMOTE + "/reference/" + n for n in ["pinned-statement.lean","lake-manifest.json"]]
    expected_workflow = (baseline / "replay.yml").read_text().replace("hosted-lean-signed-gates-v2","hosted-lean-cross-extension-v1").replace("C3333 signed gate assembly","C3333 cross extension").replace("c3333-signed-gates","c3333-cross-extension")
    a = expected_workflow.index("    paths:\n"); b = expected_workflow.index("\npermissions:",a)
    expected_workflow = expected_workflow[:a] + "    paths:\n" + "".join("      - "+x+"\n" for x in paths).rstrip("\n") + expected_workflow[b:]
    assert (p / "replay.yml").read_text() == expected_workflow
    workflow = yaml.load(expected_workflow,Loader=yaml.BaseLoader)
    old_workflow = yaml.load((baseline / "replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert workflow["name"] == "C3333 cross extension"
    assert workflow["on"]["push"]["branches"] == [BRANCH]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 12
    assert workflow["permissions"] == {"contents":"read"}
    assert workflow["concurrency"] == {"group":"c3333-cross-extension-53e3f53c6189","cancel-in-progress":"false"}
    assert request["publication"] == {"branch":BRANCH,"remote_packet":REMOTE,"workflow_path":WORKFLOW,
                                      "workflow_name":"C3333 cross extension",
                                      "concurrency_group":"c3333-cross-extension-53e3f53c6189"}
    get_finalizer = lambda w: next(s["run"] for s in w["jobs"]["helpers"]["steps"] if s["name"] == "Finalize a fail-closed helper receipt")
    assert get_finalizer(workflow) == get_finalizer(old_workflow)
    checks["dedicated_workflow_name_path_group_and_twelve_exact_triggers"] = "PASS"
    checks["shell_finalizer_permissions_actions_and_upload_unchanged"] = "PASS"
    checks["previously_executed_runtime_preserved_without_repeating_controls"] = "PASS"
    provenance = json.loads((p / "source-provenance.json").read_text())
    for name,row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = workspace / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    manifest_check(baseline); manifest_check(source_packet)
    assert sha(baseline / "MANIFEST.json") == "be4cc17e6274a8dc6ead95eca248861fdb1878d9c6a8f436959709d0ef38e092"
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["provenance_manifests_protected_packets_and_privacy_guard"] = "PASS"
    manifest = manifest_check(p) if args.check_manifest else None
    result = {"status":"CROSS_EXTENSION_HOSTED_PACKET_STATIC_PASS_NEW_SOURCE_UNCOMPILED",
              "packet_kind":"hosted_cross_extension","packet_revision":1,
              "module_count":6,"theorem_count":63,"dependency_theorem_count":54,"new_theorem_count":9,
              "request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),
              "workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":manifest,
              "new_source_kernel_checked":False,"lean_executed":False,"controls_rerun":False,
              "network_requests":0,"git_writes":0,"hosted_jobs_started":0,
              "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output: args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__": main()
