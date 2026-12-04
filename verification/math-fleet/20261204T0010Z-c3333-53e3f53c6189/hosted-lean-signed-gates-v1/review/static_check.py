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
NAMES = ["Geometry35", "Sinz35", "Encoding35", "CounterGates35Review", "SignedGateAssembly35Review"]
COUNTS = [23, 7, 7, 6, 11]
REMOTE = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-signed-gates-v1"
BRANCH = "verification/math-fleet/20261204-c3333-53e3f53c6189"
WORKFLOW = ".github/workflows/c3333-signed-gates.yml"
SOURCE_SHA = "0ca2fd74c7481a1b44dbc01059a00d81d94821e7ba9aa236bd6cace7e8d0adcc"
RECEIPT_SHA = "5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2"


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
    baseline = workspace / "hosted-lean-bridges-v4"
    source_packet = workspace / "c3333-signed-gate-assembly-review"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("signed_static_driver", p / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(p)
    assert driver.MODULES == NAMES and driver.ORIGINAL_MODULES == NAMES[:3]
    assert request["packet_kind"] == "hosted_signed_gate_assembly" and request["packet_revision"] == 1
    assert [len(m["declarations"]) for m in request["modules"]] == COUNTS
    assert (driver.THEOREM_COUNT, driver.NEW_THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT) == (54, 11, 43)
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
    assert len(all_names) == len(set(all_names)) == 54
    assert sha(p / "derived/SignedGateAssembly35Review.lean") == SOURCE_SHA
    assert sha(source_packet / "MANIFEST.json") == "3803ec34272fdc7500ed983cd6228b1b39faf062eaf2d8ee2de5e61a41461530"
    audit = driver.audit_source(request)
    assert audit == (p / "review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^import (\S+)$", audit, re.M) == NAMES
    assert re.findall(r"^#print axioms (\S+)$", audit, re.M) == all_names
    checks["exact_five_module_54_report_closure_43_checked_plus_11_new"] = "PASS"
    checks["frozen_sources_pins_policy_imports_and_exact_axiom_print_inventory"] = "PASS"
    checks["generated_exact_audit_source"] = "PASS"
    raw = p / "reference/actual-v3-helper-receipt.json"
    assert sha(raw) == RECEIPT_SHA and raw.stat().st_size == 52274
    receipt = json.loads(raw.read_text())
    assert receipt["pins"] == driver.PINS and receipt["pinned_inputs_verified"] is True
    assert receipt["evidence_commit"] == "a0eadd18db344d0110803487e46ef3136025d29e"
    assert receipt["helper_check_passed"] is False
    assert receipt["diagnostic_audit_scope"] == "successful_modules_only"
    assert receipt["observed_axiom_report_count"] == 149
    assert receipt["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows = {row["module"]: row for row in receipt["compile_ledger"]["modules"]}
    for m in request["modules"][:4]:
        assert rows[m["name"]]["kernel_compile_success"] is True
        assert rows[m["name"]]["source_sha256"] == receipt["source_sha256"][m["name"]] == m["sha256"]
        assert all(name in receipt["axioms"] and set(receipt["axioms"][name]) <= driver.ALLOWED_AXIOMS for name in m["declarations"])
    artifact = json.loads((p / "reference/actual-v3-artifact-integrity.json").read_text())
    assert artifact["integrity_passed"] is True and artifact["raw_receipt_sha256"] == RECEIPT_SHA
    checks["genuine_v3_dependency_compilation_and_43_allowed_reports_without_full_acceptance"] = "PASS"
    old = (baseline / "run_hosted.py").read_text()
    actual = (p / "run_hosted.py").read_text()
    cfg = json.loads((p / "review/runtime-config-delta.json").read_text())
    desired = {"MODULE_HASHES": {m["name"]: m["sha256"] for m in request["modules"]},
               "MODULE_IMPORTS": {m["name"]: m["imports"] for m in request["modules"]},
               "PACKET_KIND": "hosted_signed_gate_assembly", "PACKET_REVISION": 1,
               "THEOREM_COUNT": 54, "NEW_THEOREM_COUNT": 11, "DEPENDENCY_THEOREM_COUNT": 43,
               "MODULE_SECONDS": dict(zip(NAMES, [480,480,480,120,300]))}
    assert cfg["top_level_assignments"] == desired
    expected = old
    for n in ast.parse(old).body:
        if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id in desired:
            name = n.targets[0].id
            fragment = ast.get_source_segment(old, n)
            assert expected.count(fragment) == 1
            expected = expected.replace(fragment, name + " = " + json.dumps(desired[name], indent=4), 1)
    labels = {"Expected the isolated hosted bridge v4 request": "Expected the isolated signed gate assembly v1 request",
              "Expected exactly 189 distinct helper theorems": "Expected exactly 54 distinct helper theorems"}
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
    expected_workflow = (baseline / "replay.yml").read_text().replace("hosted-lean-bridges-v4","hosted-lean-signed-gates-v1").replace("C3333 independent Lean bridges","C3333 signed gate assembly").replace("c3333-independent-bridges","c3333-signed-gates")
    a = expected_workflow.index("    paths:\n"); b = expected_workflow.index("\npermissions:",a)
    expected_workflow = expected_workflow[:a] + "    paths:\n" + "".join("      - "+x+"\n" for x in paths).rstrip("\n") + expected_workflow[b:]
    assert (p / "replay.yml").read_text() == expected_workflow
    workflow = yaml.load(expected_workflow,Loader=yaml.BaseLoader)
    old_workflow = yaml.load((baseline / "replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert workflow["name"] == "C3333 signed gate assembly"
    assert workflow["on"]["push"]["branches"] == [BRANCH]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 11
    assert workflow["permissions"] == {"contents":"read"}
    assert workflow["concurrency"] == {"group":"c3333-signed-gates-53e3f53c6189","cancel-in-progress":"false"}
    get_finalizer = lambda w: next(s["run"] for s in w["jobs"]["helpers"]["steps"] if s["name"] == "Finalize a fail-closed helper receipt")
    assert get_finalizer(workflow) == get_finalizer(old_workflow)
    controls = json.loads((p / "reference/historical-memory-events-controls.json").read_text())
    assert controls["driver_sha256"] == sha(baseline / "run_hosted.py")
    assert controls["helper_source_sha256"] == hashlib.sha256(after["read_cgroup_memory_events"].encode()).hexdigest()
    checks["dedicated_workflow_name_path_group_and_eleven_exact_triggers"] = "PASS"
    checks["shell_finalizer_permissions_actions_and_upload_unchanged"] = "PASS"
    checks["historical_runtime_controls_bound_and_not_rerun"] = "PASS"
    provenance = json.loads((p / "source-provenance.json").read_text())
    for name,row in provenance["packet_inputs"].items():
        f = p / name
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in provenance["protected_workspace_files"]:
        f = workspace / row["path"]
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    manifest_check(baseline); manifest_check(source_packet)
    assert sha(baseline / "MANIFEST.json") == "8527ef2e7084075e5c9864f266e069b03c9775055aff956fa8018ea34dc811fe"
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["provenance_manifests_protected_packets_and_privacy_guard"] = "PASS"
    manifest = manifest_check(p) if args.check_manifest else None
    result = {"status":"SIGNED_HOSTED_PACKET_STATIC_CHECKS_PASSED_NEW_SOURCE_UNCOMPILED",
              "packet_kind":"hosted_signed_gate_assembly","packet_revision":1,
              "module_count":5,"theorem_count":54,"dependency_theorem_count":43,"new_theorem_count":11,
              "request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),
              "workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":manifest,
              "new_source_kernel_checked":False,"lean_executed":False,"controls_rerun":False,
              "network_requests":0,"git_writes":0,"hosted_jobs_started":0,
              "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output: args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__": main()
