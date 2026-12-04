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
NAMES = ["Geometry35", "Sinz35", "Encoding35", "CounterGates35Review", "SignedGateAssembly35Review", "WeightedNetwork35ReviewPrefixA", "WeightedNetwork35ReviewPrefixB", "WeightedNetwork35ReviewPrefixC"]
COUNTS = [23, 7, 7, 6, 11, 1, 7, 8]
REMOTE = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-weighted-prefix-v1"
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
WORKFLOW = ".github/workflows/c3333-weighted-prefix.yml"
FULL_SOURCE_SHA = "cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730"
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
    source_packet = workspace / "c3333-weighted-prefix-preparation-v1"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("weighted_prefix_static_driver", p / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(p)
    assert driver.MODULES == NAMES and driver.ORIGINAL_MODULES == NAMES[:3]
    assert request["packet_kind"] == "hosted_weighted_prefix_diagnostics" and request["packet_revision"] == 1
    assert [len(m["declarations"]) for m in request["modules"]] == COUNTS
    assert (driver.THEOREM_COUNT, driver.NEW_THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT) == (70, 16, 54)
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
    assert len(all_names) == len(set(all_names)) == 70
    old_request = json.loads((baseline / "helper-request.json").read_text())
    assert request["pins"] == old_request["pins"]
    for m, old_m in zip(request["modules"][:5], old_request["modules"]):
        for field in ["name", "source", "bytes", "sha256", "declarations", "imports", "local_imports"]:
            assert m[field] == old_m[field]
        assert (p / m["source"]).read_bytes() == (baseline / old_m["source"]).read_bytes()
        if m["name"] in driver.ORIGINAL_MODULES:
            for field in ["source_commit", "original_path", "source_repository"]:
                assert m[field] == old_m[field]
    assert request["diagnostic_only"] is True and request["full_weighted_module_checked"] is False
    assert request["full_weighted_reports_still_required"] == 11
    assert request["full_weighted_request_reports_still_required"] == 65
    construction = json.loads((p / "reference/prefix-source-PROVENANCE.json").read_text())
    full_file = p / "reference/failed-weighted-v2-WeightedNetwork35Review.lean"
    full = full_file.read_bytes()
    assert len(full) == 84239 and sha(full_file) == FULL_SOURCE_SHA
    assert construction["full_weighted_source_sha256"] == FULL_SOURCE_SHA
    basis_names = driver.source_policy(full_file)["declared_theorems"]
    assert len(basis_names) == 11
    pins = ["2d28bc91703f823313f70b7e91cce0584e4e9b57f188373ba140b08d052ad954",
            "0854c7809738d320c74c5101fe681548640a083c06f62ffafde2e4adfb75206e",
            "df5678a1a3067d2a3ff6d12c53ed4dd90c6b3ba406e2caa6e29601a41a146416"]
    for row, module, tag, count, cut, lines, pin in zip(construction["prefixes"], request["modules"][5:],
            "ABC", [1,7,8], [19955,30194,82481], [353,474,1402], pins, strict=True):
        namespace = "Packing35.WeightedPrefix" + tag + "Review"
        assert row["module"] == module["name"] and row["file"] == module["source"].split("/")[-1]
        assert row["full_prefix_bytes"] == cut and row["full_prefix_lines"] == lines
        prefix = full[:cut]
        assert prefix.count(b"\n") == lines and hashlib.sha256(prefix).hexdigest() == row["original_prefix_sha256"]
        old_open = b"namespace Packing35.WeightedNetworkReview\n"
        new_open = ("namespace " + namespace + "\n").encode()
        assert prefix.count(old_open) == prefix.count(b"Packing35.WeightedNetworkReview") == 1
        renamed = prefix.replace(old_open, new_open, 1)
        assert hashlib.sha256(renamed).hexdigest() == row["renamed_prefix_sha256"]
        expected_names = [name.replace("Packing35.WeightedNetworkReview.", namespace + ".", 1) for name in basis_names[:count]]
        assert expected_names == row["theorems"] == module["declarations"]
        suffix = ("\n" + "\n".join("#print axioms " + name.rsplit(".",1)[-1] for name in expected_names)
                  + "\n\nend " + namespace + "\n").encode()
        assert hashlib.sha256(suffix).hexdigest() == row["appended_suffix_sha256"]
        f = p / module["source"]
        assert f.read_bytes() == renamed + suffix and sha(f) == pin == row["source_sha256"]
        code = driver.lean_code(f.read_text())
        assert re.findall(r"^namespace (\S+)$", code, re.M) == [namespace]
        assert re.findall(r"^end (\S+)$", code, re.M) == [namespace]
        assert re.search(r"\bset_option\b", code) is None
        assert row["namespace_closed"] is True and row["opening_namespace_substitutions"] == 1
        assert row["body_and_table_bytes_otherwise_unchanged"] is True
    assert "WeightedNetwork35Review" not in driver.MODULES
    assert construction["diagnostic_module_count"] == 8 and construction["diagnostic_report_count"] == 70
    assert construction["prefix_results_replace_full_acceptance"] is False and construction["internal_oom_boundary_inferred"] is False
    for original, copied in [("MANIFEST.json", "prefix-source-MANIFEST.json"), ("PROVENANCE.json", "prefix-source-PROVENANCE.json")]:
        assert (p / "reference" / copied).read_bytes() == (source_packet / original).read_bytes()
    review = p / "reference/WEIGHTED-PREFIX-PREPARATION-V1-SOURCE-REVIEW.json"
    assert sha(review) == "38b74574637c239b11fe2643380ebfb6a8efff866bd60ca54d5c2a60f24292fe"
    assert review.read_bytes() == (workspace / review.name).read_bytes()
    reviewed_construction = p / "reference/prefix-source-PRE_REVIEW_PROVENANCE.json"
    source_review = json.loads(review.read_text())
    assert reviewed_construction.stat().st_size == source_review["construction_provenance"]["bytes"]
    assert sha(reviewed_construction) == source_review["construction_provenance"]["sha256"]
    assert json.loads(reviewed_construction.read_text())["prefixes"] == construction["prefixes"]
    audit = driver.audit_source(request)
    assert audit == (p / "review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^import (\S+)$", audit, re.M) == NAMES
    assert re.findall(r"^#print axioms (\S+)$", audit, re.M) == all_names
    checks["exact_eight_module_70_report_closure_54_checked_plus_16_diagnostic"] = "PASS"
    checks["frozen_sources_pins_policy_imports_and_exact_axiom_print_inventory"] = "PASS"
    checks["generated_exact_audit_source"] = "PASS"
    checks["exact_namespace_separated_prefix_reconstruction_and_1_7_8_reports"] = "PASS"
    checks["diagnostic_scope_retains_separate_full_11_65_requirements"] = "PASS"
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
    failed_raw = p / "reference/failed-weighted-v2-helper-receipt.json"
    failed_sha = "d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa"
    assert sha(failed_raw) == failed_sha and failed_raw.stat().st_size == 23772
    failed_receipt = json.loads(failed_raw.read_text())
    assert failed_receipt["helper_check_passed"] is False and failed_receipt["pinned_inputs_verified"] is True
    assert failed_receipt["evidence_commit"] == "59aef16cf812f8cc2c9683643b30ae83f4a2c7fe"
    assert failed_receipt["request_sha256"] == sha(workspace / "hosted-lean-weighted-network-v2/helper-request.json")
    assert failed_receipt["observed_axiom_report_count"] == 54 and failed_receipt["diagnostic_audit_scope"] == "successful_modules_only"
    assert failed_receipt["diagnostic_failed_modules"] == ["WeightedNetwork35Review"] and failed_receipt["diagnostic_skipped_modules"] == []
    assert set(failed_receipt["axioms"]) == set(all_names[:54])
    failed_rows = {row["module"]:row for row in failed_receipt["compile_ledger"]["modules"]}
    for module in request["modules"][:5]:
        assert failed_rows[module["name"]]["kernel_compile_success"] is True
        assert failed_rows[module["name"]]["source_sha256"] == module["sha256"]
        assert all(set(failed_receipt["axioms"][name]) <= driver.ALLOWED_AXIOMS for name in module["declarations"])
    failed = failed_rows["WeightedNetwork35Review"]
    assert failed["source_sha256"] == FULL_SOURCE_SHA and failed["exit_code"] == -9
    assert failed["stopped_for"] is None and failed["compiler_errors"] == []
    assert failed["timeout_seconds"] == 300 and failed["elapsed_seconds"] == 214.57228691699999
    assert failed["stdout_sha256"] == failed["stderr_sha256"] == hashlib.sha256(b"").hexdigest()
    counters = lambda raw: {line.split()[0]:int(line.split()[1]) for line in raw.splitlines()}
    a,b = counters(failed["cgroup_memory_events_before"]), counters(failed["cgroup_memory_events_after"])
    assert (a["max"],a["oom"],a["oom_kill"],b["max"],b["oom"],b["oom_kill"]) == (0,0,0,7572,34,1)
    failure_integrity = json.loads((p / "reference/failed-weighted-v2-artifact-integrity.json").read_text())
    assert failure_integrity["integrity_passed"] is True and failure_integrity["raw_receipt_sha256"] == failed_sha
    assert failure_integrity["zip_bytes"] == 1123284 and failure_integrity["zip_sha256"] == "bfd5f9895d3d450c05551d2c078b381228114cd289d662837274e56d8ce702ca"
    checks["genuine_weighted_v2_false_receipt_oom_and_54_allowed_dependencies"] = "PASS"
    old = (baseline / "run_hosted.py").read_text()
    actual = (p / "run_hosted.py").read_text()
    cfg = json.loads((p / "review/runtime-config-delta.json").read_text())
    desired = {"MODULE_HASHES": {m["name"]: m["sha256"] for m in request["modules"]},
               "MODULE_IMPORTS": {m["name"]: m["imports"] for m in request["modules"]},
               "PACKET_KIND": "hosted_weighted_prefix_diagnostics", "PACKET_REVISION": 1,
               "THEOREM_COUNT": 70, "NEW_THEOREM_COUNT": 16, "DEPENDENCY_THEOREM_COUNT": 54,
               "MODULE_SECONDS": dict(zip(NAMES, [480,480,480,120,300,180,180,180]))}
    assert cfg["top_level_assignments"] == desired
    expected = old
    for n in ast.parse(old).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in desired:
            name = n.targets[0].id
            fragment = ast.get_source_segment(old, n)
            assert expected.count(fragment) == 1
            expected = expected.replace(fragment, name + " = " + json.dumps(desired[name], indent=4), 1)
    labels = {"Expected the isolated signed gate assembly v2 request": "Expected the isolated weighted prefix diagnostic v1 request",
              "Expected exactly 54 distinct helper theorems": "Expected exactly 70 distinct helper theorems"}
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
    expected_workflow = (baseline / "replay.yml").read_text().replace("hosted-lean-signed-gates-v2","hosted-lean-weighted-prefix-v1").replace("C3333 signed gate assembly","C3333 weighted prefix diagnostics").replace("c3333-signed-gates","c3333-weighted-prefix")
    a = expected_workflow.index("    paths:\n"); b = expected_workflow.index("\npermissions:",a)
    expected_workflow = expected_workflow[:a] + "    paths:\n" + "".join("      - "+x+"\n" for x in paths).rstrip("\n") + expected_workflow[b:]
    assert (p / "replay.yml").read_text() == expected_workflow
    workflow = yaml.load(expected_workflow,Loader=yaml.BaseLoader)
    old_workflow = yaml.load((baseline / "replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert workflow["name"] == "C3333 weighted prefix diagnostics"
    assert workflow["on"]["push"]["branches"] == [BRANCH]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 14
    assert workflow["permissions"] == {"contents":"read"}
    assert workflow["concurrency"] == {"group":"c3333-weighted-prefix-53e3f53c6189","cancel-in-progress":"false"}
    assert request["publication"] == {"branch":BRANCH,"remote_packet":REMOTE,"workflow_path":WORKFLOW,
                                      "workflow_name":"C3333 weighted prefix diagnostics",
                                      "concurrency_group":"c3333-weighted-prefix-53e3f53c6189"}
    get_finalizer = lambda w: next(s["run"] for s in w["jobs"]["helpers"]["steps"] if s["name"] == "Finalize a fail-closed helper receipt")
    assert get_finalizer(workflow) == get_finalizer(old_workflow)
    checks["dedicated_workflow_name_path_group_and_fourteen_exact_triggers"] = "PASS"
    checks["shell_finalizer_permissions_actions_and_upload_unchanged"] = "PASS"
    checks["previously_executed_runtime_preserved_without_repeating_controls"] = "PASS"
    provenance = json.loads((p / "source-provenance.json").read_text())
    for name,row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = workspace / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    manifest_check(baseline)
    assert manifest_check(source_packet)["sha256"] == provenance["prefix_source_manifest_sha256"] == "9eae55114b6f3d269b937e2ea585dd84d0d9dfd6a45a964e2a8a15372cba108f"
    assert sha(baseline / "MANIFEST.json") == "be4cc17e6274a8dc6ead95eca248861fdb1878d9c6a8f436959709d0ef38e092"
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["provenance_manifests_protected_packets_and_privacy_guard"] = "PASS"
    manifest = manifest_check(p) if args.check_manifest else None
    result = {"status":"WEIGHTED_PREFIX_DIAGNOSTIC_STATIC_PASS_UNCOMPILED",
              "packet_kind":"hosted_weighted_prefix_diagnostics","packet_revision":1,
              "diagnostic_only":True,"full_weighted_module_checked":False,
              "full_weighted_reports_still_required":11,"full_weighted_request_reports_still_required":65,
              "module_count":8,"theorem_count":70,"dependency_theorem_count":54,"new_theorem_count":16,
              "request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),
              "workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":manifest,
              "new_source_kernel_checked":False,"lean_executed":False,"controls_rerun":False,
              "network_requests":0,"git_writes":0,"hosted_jobs_started":0,
              "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output: args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__": main()
