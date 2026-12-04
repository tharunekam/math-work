#!/usr/bin/env python3
"""Check the local q0_axis0 request, its exact previous evidence, and optional seal."""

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
BASE = "hosted-lean-weighted-network-v4"
SIGNED = "hosted-lean-signed-gates-v2"
SOURCE = "c3333-q0-axis0-soundness-v1"
Q0 = "Q0Axis0Soundness35Review"
SOURCE_MANIFEST = "600cc0f85d49055a6ddb8c233157334723397b5e640d662fcc716c47c64fb23e"
WEIGHTED_MANIFEST = "aea4ebe40fe1401b033219382f4d7adbb0e20669228c8e423aeb8ffa155c68b7"
SIGNED_MANIFEST = "be4cc17e6274a8dc6ead95eca248861fdb1878d9c6a8f436959709d0ef38e092"
Q0_SHA = "25ce456037d1ee206e68e861e4f8bafdb662c47d30ac3ce5e9c0725f143fe3e4"
WEIGHTED_SHA = "fa54ee2fdae0f1dd873ed71444dd7fd26ae4573cc3d3222b1b5fb96719f6e628"
SIGNED_RAW = "dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8"
WEIGHTED_RAW = "a0580f91db746a7ad565638ca8f3b6253ae4de337e60ce6e0d6acac22ff9d346"
SIGNED_INTEGRITY = "f286a2c9dffbd248451e51afafbb0b31d8986b1f1d51de5c415e6977a8164212"
WEIGHTED_INTEGRITY = "c0864d13875109b7998979a319d4a6a13c2409d915875936ef4b0dc71ca25b64"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    return json.loads(path.read_bytes())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manifest(folder, expected=None):
    manifest_path = folder / "MANIFEST.json"
    actual = sha(manifest_path)
    if expected is not None:
        assert actual == expected, folder
    records = read(manifest_path)["files"]
    names = set()
    for record in records:
        relative = Path(record["path"])
        assert not relative.is_absolute() and ".." not in relative.parts
        assert str(relative) not in names
        names.add(str(relative))
        file = folder / relative
        assert file.is_file() and not file.is_symlink()
        assert record["bytes"] == file.stat().st_size and record["sha256"] == sha(file), file
    assert names | {"MANIFEST.json"} == {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}
    return {"sha256":actual,"bound_files":len(names),"bound_bytes":sum(record["bytes"] for record in records)}


def check_prior(ref, label, runtime, run, head, raw_hash, integrity_hash):
    prior = read(ref / (label + "-request.json"))
    rawpath = ref / (label + "-receipt.json")
    intpath = ref / (label + "-integrity.json")
    receipt = read(rawpath)
    integrity = read(intpath)
    recovery = read(ref / (label + "-recovery.json"))
    assert sha(rawpath) == raw_hash and sha(intpath) == integrity_hash
    assert sha(ref / (label + "-request.json")) == receipt["request_sha256"]
    assert (ref / (label + "-request.json")).read_bytes() == (runtime / "helper-request.json").read_bytes()
    assert receipt["helper_check_passed"] is True and receipt["kernel_compile_success"] is True
    assert receipt["pinned_inputs_verified"] is True and receipt["axioms_allowed"] is True
    assert receipt["diagnostic_audit_scope"] == "all_modules"
    assert receipt["missing_axiom_reports"] == receipt["duplicate_axiom_reports"] == []
    assert receipt["audit_json_parse_error_lines"] == []
    assert receipt["evidence_commit"] == integrity["commit"] == recovery["commit"] == head
    assert integrity["run_id"] == recovery["run_id"] == run
    assert integrity["raw_receipt_sha256"] == recovery["receipt_sha256"] == raw_hash
    assert integrity["integrity_passed"] is True and integrity["hosted_helper_check_passed"] is True
    assert recovery["passed"] is True and len(recovery["gates"]) == 23 and all(recovery["gates"].values())
    assert integrity["all_successful_olean_hashes_match"] is True
    assert integrity["all_source_and_stdout_stderr_hashes_match"] is True
    names = [n for m in prior["modules"] for n in m["declarations"]]
    assert set(receipt["axioms"]) == set(names)
    assert len(names) == len(set(names)) == receipt["observed_axiom_report_count"] == integrity["axiom_report_count"]
    assert all(set(axioms) <= ALLOWED for axioms in receipt["axioms"].values())
    for module, row in zip(prior["modules"], receipt["compile_ledger"]["modules"], strict=True):
        assert row["module"] == module["name"] and row["kernel_compile_success"] is True
        assert row["source_sha256"] == module["sha256"] == sha(runtime / module["source"])
    return prior


def compare_diff(packet, baseline, path, name):
    before, after = (baseline / path).read_text(), (packet / path).read_text()
    expected = "".join(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
        fromfile=baseline.name+"/"+path, tofile=packet.name+"/"+path))
    assert (packet/"review"/name).read_text() == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check-manifest", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable verification.")
    packet = args.packet.resolve()
    workspace = packet.parent
    weighted, signed, source = (workspace / x for x in (BASE, SIGNED, SOURCE))
    ref = packet / "reference"
    checks = {}
    for f in packet.rglob("*.py"):
        ast.parse(f.read_text(), filename=str(f))
    for f in packet.rglob("*.json"):
        read(f)
    subprocess.run(["bash", "-n", str(packet / "run_hosted.sh")], check=True, timeout=10)
    checks["packet_python_shell_json_syntax"] = "PASS"
    for directory, pin in [(weighted,WEIGHTED_MANIFEST),(signed,SIGNED_MANIFEST),(source,SOURCE_MANIFEST)]:
        check_manifest(directory,pin)
    provenance = read(packet / "source-provenance.json")
    for alias, record in provenance["local_inputs"].items():
        copy = ref / alias
        assert copy.read_bytes() == (workspace / record["workspace_path"]).read_bytes()
        assert copy.stat().st_size == record["bytes"] and sha(copy) == record["sha256"]
    assert provenance["source_manifest_sha256"] == sha(ref/"source-MANIFEST.json") == SOURCE_MANIFEST
    checks["three_frozen_input_manifests_and_reference_bindings"] = "PASS"
    older = check_prior(ref,"signed-v2",signed,47267141299,
        "a78be2d1a88df4fb667b658f2b2dcf30b2e5360e",SIGNED_RAW,SIGNED_INTEGRITY)
    basis = check_prior(ref,"weighted-v4",weighted,47289533678,
        "b2c408e5ef4042f0e3135652f20d542a3be5cf8b",WEIGHTED_RAW,WEIGHTED_INTEGRITY)
    assert len(older["modules"]) == 5 and len(basis["modules"]) == 6
    assert sum(len(x["declarations"]) for x in older["modules"]) == 54
    assert sum(len(x["declarations"]) for x in basis["modules"]) == 65
    checks["genuine_signed_five_module_54_report_prerequisite"] = "PASS"
    checks["genuine_weighted_v4_runtime_and_method_reference"] = "PASS"
    spec = importlib.util.spec_from_file_location("q0_axis0_static_driver", packet/"run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(packet)
    modules = request["modules"]
    assert request["packet_kind"] == "hosted_q0_axis0" and request["packet_revision"] == 1
    assert request["pins"] == older["pins"] == basis["pins"]
    assert modules[:5] == basis["modules"][:5]
    for module, prior in zip(modules[:5], older["modules"], strict=True):
        assert module["name"] == prior["name"] and module["declarations"] == prior["declarations"]
        assert (packet/module["source"]).read_bytes() == (signed/prior["source"]).read_bytes()
    assert [m["name"] for m in modules] == [m["name"] for m in older["modules"]] + [Q0]
    assert [len(m["declarations"]) for m in modules] == [23,7,7,6,11,10]
    assert (driver.DEPENDENCY_THEOREM_COUNT,driver.NEW_THEOREM_COUNT,driver.THEOREM_COUNT) == (54,10,64)
    assert driver.ORIGINAL_MODULES == ["Geometry35","Sinz35","Encoding35"]
    assert driver.ALLOWED_AXIOMS == ALLOWED
    assert request["runtime_and_proof_method_basis"]["weighted_module_required_or_imported"] is False
    assert sorted(f.name for f in (packet/"derived").glob("*.lean")) == sorted(m["name"]+".lean" for m in modules)
    assert driver.audit_source(request) == (packet/"review/A214294IndependentHelperAudit.lean").read_text()
    checks["six_runtime_sources_exact_imports_and_64_required_audit_reports"] = "PASS"
    new = modules[-1]
    manifest = read(source/"MANIFEST.json")
    q0_path = packet/new["source"]
    assert sha(q0_path) == new["sha256"] == Q0_SHA and q0_path.stat().st_size == 62238
    assert q0_path.read_bytes() == (source/(Q0+".lean")).read_bytes()
    assert new["declarations"] == manifest["all_theorems"]
    assert new["imports"] == new["local_imports"] == ["SignedGateAssembly35Review"]
    expected_shorts = [f"axis_level_{i}_conservation" for i in range(5)] + [
        "axis_gates_conservation","axis_formula_eq","axis_units_iff","axis_units_value","axis_exact_twenty_five"]
    assert new["declarations"] == ["Packing35.Q0Axis0SoundnessReview."+s for s in expected_shorts]
    assert re.findall(r"^#print axioms (\S+)$",q0_path.read_text(),re.M) == expected_shorts
    assert re.search(r"^\s*set_option\b",driver.lean_code(q0_path.read_text()),re.M) is None
    assert sha(ref/"source-SOURCE-REVIEW.json") == new["independent_source_review_sha256"] == "b9ddca95ab60760f7782bdb603b1d5f2eb46b82cea8698c808b6415633090e66"
    checks["frozen_q0_source_single_signed_import_and_ten_declarations"] = "PASS"
    rendered=read(ref/"source-RENDERED-DATA-CHECK.json")
    data=read(ref/"source-DATA-PROVENANCE.json")
    concrete=request["concrete_network"]
    assert sha(ref/"source-RENDERED-DATA-CHECK.json")==concrete["rendered_data_check_sha256"]==manifest["independent_rendered_data_check_sha256"]
    assert rendered["passed"] is True and rendered["source_sha256"] == Q0_SHA
    assert rendered["parsed_exact_CNF_rows"] == concrete["clauses"] == 629
    assert rendered["parsed_ordered_gates"] == concrete["gates"] == 46
    assert rendered["parsed_signed_input_occurrences"] == concrete["signed_input_occurrences"] == 49
    assert rendered["parsed_distinct_boundary_variables"] == concrete["distinct_boundary_variables"] == 43
    assert data["one_based_rows_inclusive"] == concrete["one_based_clause_range"] == [62339,62967]
    assert data["gate_clauses"] == concrete["gate_clauses"] == 623 and concrete["unit_clauses"] == 6
    assert data["positive_occurrences"] == 25 and data["negative_occurrences"] == 24
    assert rendered["parsed_exact_six_units"] == [9455,-9479,-9491,9497,9499,-9500]
    assert rendered["implied_bit_value"] == concrete["output_target"] == 25
    assert sha(ref/"source-q0-axis0-block.cnf") == concrete["block_sha256"] == data["clause_file_sha256"]
    assert request["new_modules_kernel_checked"] is False and request["hosted_job_started"] is False
    checks["saved_629_rows_46_gates_49_signed_occurrences_and_six_units_bound"] = "PASS"
    cfg=read(packet/"review/runtime-config-delta.json")
    changes=cfg["driver_replacements_after_limitations"]
    assert changes=={
        "WeightedNetwork35Review":Q0, WEIGHTED_SHA:Q0_SHA,
        'PACKET_KIND = "hosted_weighted_network"':'PACKET_KIND = "hosted_q0_axis0"',
        "PACKET_REVISION = 4":"PACKET_REVISION = 1","THEOREM_COUNT = 65":"THEOREM_COUNT = 64",
        "NEW_THEOREM_COUNT = 11":"NEW_THEOREM_COUNT = 10",
        "the isolated weighted network v4 request":"the isolated q0_axis0 soundness v1 request",
        "exactly 65 distinct helper theorems":"exactly 64 distinct helper theorems"}
    base_driver=(weighted/"run_hosted.py").read_text()
    start=base_driver.index('"limitations": [')+len('"limitations": ')
    end=base_driver.index(']}',start)+1
    limits=cfg["receipt_limitations"]
    assert isinstance(limits,list) and all(isinstance(x,str) for x in limits)
    rebuilt=base_driver[:start]+json.dumps(limits,ensure_ascii=False,indent=4)+base_driver[end:]
    for before,after in changes.items():
        rebuilt=rebuilt.replace(before,after)
    assert rebuilt==(packet/"run_hosted.py").read_text()
    assert (packet/"run_hosted.sh").read_bytes()==(weighted/"run_hosted.sh").read_bytes()
    assert driver.MODULE_SECONDS==dict(zip([m["name"] for m in modules],[480,480,480,120,300,300],strict=True))
    assert (driver.COMPILE_SECONDS,driver.AUDIT_SECONDS,driver.RESERVE_BYTES)==(1500,180,512*1024*1024)
    assert request["resource_policy"]=={"module_seconds":driver.MODULE_SECONDS,"source_seconds":1320,
        "audit_reserve_seconds":180,"absolute_compile_seconds":1500,"memory":"6g","cpus":2}
    assert "--memory 6g --cpus 2" in (packet/"run_hosted.sh").read_text()
    assert "--network none" in (packet/"run_hosted.sh").read_text()
    compare_diff(packet,weighted,"run_hosted.py","runtime-changes.diff")
    checks["whole_driver_reconstruction_with_allowed_inventory_and_description_edits"] = "PASS"
    checks["exact_shell_compile_limits_policy_and_partial_audit_failure_semantics"] = "PASS"
    old_workflow=(weighted/"replay.yml").read_text()
    wf_changes=cfg["workflow_replacements"]
    assert wf_changes=={BASE:packet.name,"C3333 weighted counter network":"C3333 quadrant signed counter",
        "c3333-weighted-network":"c3333-q0-axis0","WeightedNetwork35Review":Q0}
    for before,after in wf_changes.items():
        old_workflow=old_workflow.replace(before,after)
    assert old_workflow==(packet/"replay.yml").read_text()
    flow=yaml.load(old_workflow,Loader=yaml.BaseLoader)
    pub=request["publication"]
    assert flow["name"]==pub["workflow_name"]=="C3333 quadrant signed counter"
    assert pub["workflow_path"]==".github/workflows/c3333-q0-axis0.yml"
    assert flow["concurrency"]=={"group":"c3333-q0-axis0-53e3f53c6189","cancel-in-progress":"false"}
    assert flow["permissions"]=={"contents":"read"} and flow["on"]["push"]["branches"]==[pub["branch"]]
    expected_files=["run_hosted.py","run_hosted.sh","helper-request.json"]+[m["source"] for m in modules]+["reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert flow["on"]["push"]["paths"] == [pub["workflow_path"]]+[pub["remote_packet"]+"/"+f for f in expected_files]
    compare_diff(packet,weighted,"replay.yml","workflow-changes.diff")
    checks["dedicated_workflow_twelve_exact_trigger_paths_and_preserved_finalizer"] = "PASS"
    assert not any(x.suffix.lower() in {".zip",".gz",".tar",".zst"} for x in packet.rglob("*") if x.is_file())
    result={"status":"Q0_AXIS0_HOSTED_STATIC_PASS_NEW_SOURCE_UNCOMPILED","packet_kind":"hosted_q0_axis0",
        "packet_revision":1,"required_modules":6,"required_reports":64,"retained_dependency_reports":54,
        "new_reports":10,"request_sha256":sha(packet/"helper-request.json"),
        "driver_sha256":sha(packet/"run_hosted.py"),"workflow_sha256":sha(packet/"replay.yml"),
        "checks":checks,"manifest_checked":check_manifest(packet) if args.check_manifest else None,
        "kernel_checked":False,"lean_executed":False,"source_author_checkers_rerun":False,
        "historical_controls_rerun":False,"network_requests":0,"external_jobs_started":0,
        "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__":
    main()
