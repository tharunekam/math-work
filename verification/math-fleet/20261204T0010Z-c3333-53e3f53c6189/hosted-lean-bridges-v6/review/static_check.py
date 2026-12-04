#!/usr/bin/env python3
"""Focused offline V6 source/inventory checks; no Lean, solver, network or launch."""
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
BASE_MANIFEST = "70edc815d0819e28b97fc52a8186b02578460551c3d66f3c43e807b6a4288e63"
PATTERN_MANIFEST = "c1cb3ceab232c94b3f20f7322ce11f4b9cf47073232edea9c9e66ab1072daf0d"
OLD_PATTERN = "43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162"
NEW_PATTERN = "3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45"
FAILURE = "dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984"
NEW_HELPERS = ["Packing35.PatternNormalizationReview.transposeRows_parity", "Packing35.PatternNormalizationReview.transposeRaw_parity"]


def sha(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()


def manifest_check(p):
    data = json.loads((p / "MANIFEST.json").read_text())
    found = set()
    for row in data["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in found
        found.add(row["path"])
        f = p / rel
        assert f.is_file() and not f.is_symlink()
        assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"], row["path"]
    assert {str(f.relative_to(p)) for f in p.rglob("*") if f.is_file()} == found | {"MANIFEST.json"}
    return {"sha256": sha(p / "MANIFEST.json"), "bound_files": len(found),
            "bound_bytes": sum(row["bytes"] for row in data["files"])}


def declarations(code):
    """Extract these pinned simple top-level declarations without elaboration."""
    starts=list(re.finditer(r"(?m)^(?:(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z_0-9.]*)\b|(?:#check|#print|namespace|end)\b)",code))
    headers,bodies,definitions={},{},{}
    for i,start in enumerate(starts):
        if start.group(1) is None:continue
        chunk=code[start.start():starts[i+1].start() if i+1<len(starts) else len(code)].strip()
        name=start.group(2)
        if start.group(1) in {"theorem","lemma"}:
            split=re.search(r":=\s*by\b",chunk)
            assert split is not None,name
            headers[name]=" ".join(chunk[:split.start()].split())
            bodies[name]=" ".join(chunk[split.start():].split())
        else:definitions[name]=" ".join(chunk.split())
    return headers,bodies,definitions


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    p = args.packet.resolve()
    w = p.parent
    old = w / "hosted-lean-bridges-v5"
    source = w / "c3333-pattern-normalization-review-v4"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("v6_focused_driver", p / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(p)
    before = json.loads((old / "helper-request.json").read_text())
    assert request["packet_kind"] == "hosted_lean_bridges" and request["packet_revision"] == 6
    assert (driver.THEOREM_COUNT, driver.NEW_THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT) == (191,138,53)
    assert [len(m["declarations"]) for m in request["modules"]] == [23,7,7,3,8,5,11,6,37,42,16,26]
    assert request["previously_checked_exact_module_count"] == 11
    assert request["previously_checked_exact_report_count"] == 165 and request["reports_pending_corrected_sources"] == 26
    assert request["pins"] == before["pins"] == driver.PINS
    assert request["hosted_job_started"] is False and request["new_modules_kernel_checked"] is False
    assert driver.ORIGINAL_MODULES == ["Geometry35","Sinz35","Encoding35"]
    assert driver.ALLOWED_AXIOMS == {"propext","Classical.choice","Quot.sound"}
    for a,b in zip(request["modules"],before["modules"],strict=True):
        for key in ["name","source","imports","local_imports"]: assert a[key] == b[key]
        assert (p/a["source"]).read_bytes() == (w/a["local_review_source"]).read_bytes()
        if a["name"] != "PatternNormalization35Review":
            assert a["declarations"] == b["declarations"]
            assert (p/a["source"]).read_bytes() == (old/b["source"]).read_bytes()
        else:
            assert [name for name in a["declarations"] if name not in NEW_HELPERS] == b["declarations"]
            assert [name for name in a["declarations"] if name not in b["declarations"]] == NEW_HELPERS
    assert len(request["modules"]) == 12
    all_names=[name for m in request["modules"] for name in m["declarations"]]
    old_names=[name for m in before["modules"] for name in m["declarations"]]
    assert len(all_names)==len(set(all_names))==191 and len(old_names)==189
    assert [name for name in all_names if name not in NEW_HELPERS]==old_names
    checks["same_twelve_modules_all_original_189_plus_two_helpers"] = "PASS"
    checks["eleven_successful_source_bytes_preserved"] = "PASS"
    pat = p / "derived/PatternNormalization35Review.lean"
    assert sha(pat) == NEW_PATTERN and pat.stat().st_size == 36435
    assert pat.read_bytes() == (source / pat.name).read_bytes()
    old_code = driver.lean_code((old/"derived/PatternNormalization35Review.lean").read_text())
    new_code = driver.lean_code(pat.read_text())
    old_headers,old_bodies,old_defs=declarations(old_code)
    new_headers,new_bodies,new_defs=declarations(new_code)
    helper_short=[name.rsplit(".",1)[1] for name in NEW_HELPERS]
    assert len(old_headers)==24 and len(new_headers)==26
    assert [name for name in new_headers if name not in helper_short]==list(old_headers)
    assert [name for name in new_headers if name not in old_headers]==helper_short
    assert all(new_headers[name]==header for name,header in old_headers.items())
    assert old_defs==new_defs
    assert {name for name in old_bodies if old_bodies[name]!=new_bodies[name]}=={
        "transposeRaw_bounded","transposeIndex_involutive","transposeIndex_no_fixed","representatives_lower"}
    assert re.findall(r"^set_option .+$",new_code,re.M)==re.findall(r"^set_option .+$",old_code,re.M)
    old_markers=re.findall(r"^#check (.+)$",old_code,re.M)
    new_markers=re.findall(r"^#check (.+)$",new_code,re.M)
    assert [name for name in new_markers if name not in helper_short]==old_markers and len(new_markers)==16
    prints=re.findall(r"^#print axioms (.+)$",new_code,re.M)
    assert ["Packing35.PatternNormalizationReview."+name for name in prints]==request["modules"][-1]["declarations"]
    assert len(prints)==26 and len(re.findall(r"\bdecide\s+\+kernel\b",new_code))==11
    checks["all_24_original_pattern_headers_definitions_literals_and_options_preserved"] = "PASS"
    checks["exact_two_helper_addition_four_proof_body_repairs_and_26_reports"] = "PASS"
    audit = driver.audit_source(request)
    assert audit == (p/"review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^#print axioms (\S+)$",audit,re.M)==all_names
    assert re.findall(r"^#check (\S+)$",audit,re.M)==all_names
    assert re.findall(r"^import (\S+)$",audit,re.M)==driver.MODULES
    checks["full_audit_strengthened_to_all_189_original_plus_two_helpers"] = "PASS"
    raw = p/"reference/failed-v5-helper-receipt.json"
    assert sha(raw) == FAILURE and raw.stat().st_size == 55497
    r = json.loads(raw.read_text())
    assert r["helper_check_passed"] is False and r["pinned_inputs_verified"] is True
    assert r["request_sha256"] == sha(old/"helper-request.json")
    assert r["evidence_commit"] == "330124f883bbf0a30a9616edc2c3f0b7f5d65b26"
    assert r["diagnostic_failed_modules"] == ["PatternNormalization35Review"] and r["diagnostic_skipped_modules"] == []
    assert r["diagnostic_audit_scope"] == "successful_modules_only" and r["observed_axiom_report_count"] == 165
    assert r["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows = {row["module"]:row for row in r["compile_ledger"]["modules"]}
    for m in request["modules"][:-1]:
        row = rows[m["name"]]
        assert row["kernel_compile_success"] is True and row["source_sha256"] == m["sha256"]
        assert all(name in r["axioms"] and set(r["axioms"][name]) <= driver.ALLOWED_AXIOMS for name in m["declarations"])
    failed = rows["PatternNormalization35Review"]
    assert failed["source_sha256"] == OLD_PATTERN and failed["exit_code"] == -9
    assert failed["stopped_for"] is None and failed["compiler_errors"] == [] and failed["kernel_compile_success"] is False
    assert failed["elapsed_seconds"] == 53.25077604499995
    counters = lambda text: {line.split()[0]:int(line.split()[1]) for line in text.splitlines()}
    a,b = counters(failed["cgroup_memory_events_before"]),counters(failed["cgroup_memory_events_after"])
    assert (a["max"],a["oom"],a["oom_kill"],b["max"],b["oom"],b["oom_kill"]) == (0,0,0,58,1,1)
    assert (p/"reference/failed-v5-PatternNormalization35Review.jsonl").read_bytes() == b""
    assert (p/"reference/failed-v5-PatternNormalization35Review.stderr.log").read_bytes() == b""
    integrity = json.loads((p/"reference/failed-v5-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"] == FAILURE
    assert integrity["zip_bytes"] == 2533232 and integrity["zip_sha256"] == "4c62b20d88fc9169b19d52ce8b1d72724da9091ea9db61a4204080c1ebab228d"
    checks["genuine_full_v5_failure_165_allowed_reports_and_oom_observations"] = "PASS"
    checks["actual_artifact_integrity_binding_and_empty_logs"] = "PASS"
    diag_raw=p/"reference/failed-prefix-v2-helper-receipt.json"
    diag_sha="1fb935b2e54ef58c1c06aeab5892a6be0f512deb77eff2c0edbd4a6ea1f484f2"
    assert sha(diag_raw)==diag_sha and diag_raw.stat().st_size==25225
    diag=json.loads(diag_raw.read_text())
    assert diag["packet_kind"]=="hosted_pattern_prefix_diagnostics" and diag["packet_revision"]==2
    assert diag["helper_check_passed"] is False and diag["observed_axiom_report_count"]==64
    assert diag["diagnostic_audit_scope"]=="successful_modules_only" and diag["compile_ledger"]["audit"]["kernel_compile_success"] is True
    assert diag["evidence_commit"]=="6aef4870d16b302016dbd51dbb19d425e656411f"
    assert diag["request_sha256"]==sha(p/"reference/prefix-v2-helper-request.json")
    assert diag["diagnostic_failed_modules"]==["PatternPrefixDReview","PatternPrefixEReview"] and diag["diagnostic_skipped_modules"]==[]
    assert len(set(diag["axioms"]) & set(all_names))==60
    diag_rows={row["module"]:row for row in diag["compile_ledger"]["modules"]}
    assert diag_rows["PatternPrefixCReview"]["kernel_compile_success"] is True
    for name in ["PatternPrefixDReview","PatternPrefixEReview"]:
        row=diag_rows[name]
        assert row["exit_code"]==-9 and row["kernel_compile_success"] is False and row["stopped_for"] is None and row["compiler_errors"]==[]
        a,b=counters(row["cgroup_memory_events_before"]),counters(row["cgroup_memory_events_after"])
        assert b["oom_kill"]-a["oom_kill"]==1 and b["oom"]-a["oom"]==1
    diag_integrity=json.loads((p/"reference/failed-prefix-v2-artifact-integrity.json").read_text())
    assert diag_integrity["integrity_passed"] is True and diag_integrity["raw_receipt_sha256"]==diag_sha
    assert diag_integrity["zip_bytes"]==1674342 and diag_integrity["zip_sha256"]=="90f91012b2eb86b10a05e61b9cff34408f4edb0e0bdf2b3d0f264f8a3dd3c300"
    checks["genuine_c_success_d_e_independent_oom_failures_without_full_pattern_credit"]="PASS"
    delta = json.loads((p/"review/update-map.json").read_text())
    expected_delta = {OLD_PATTERN:NEW_PATTERN,"PACKET_REVISION = 5":"PACKET_REVISION = 6",
                      "THEOREM_COUNT = 189":"THEOREM_COUNT = 191", "NEW_THEOREM_COUNT = 136":"NEW_THEOREM_COUNT = 138",
                      "Expected exactly 189 distinct helper theorems":"Expected exactly 191 distinct helper theorems",
                      "all twelve modules and all 189 reports must pass again":"all twelve modules and all 191 reports must pass again",
                      "Expected the isolated hosted bridge v5 request":"Expected the isolated hosted bridge v6 request"}
    assert delta["driver_exact_replacements"] == expected_delta
    expected = (old/"run_hosted.py").read_text()
    for a,b in expected_delta.items(): assert expected.count(a) == 1; expected = expected.replace(a,b)
    assert (p/"run_hosted.py").read_text() == expected
    assert (p/"run_hosted.sh").read_bytes() == (old/"run_hosted.sh").read_bytes()
    assert driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180 and driver.MODULE_SECONDS["PatternNormalization35Review"] == 900
    assert driver.RESERVE_BYTES == 512*1024*1024
    checks["whole_driver_only_source_revision_and_stronger_inventory_replacements"] = "PASS"
    checks["runtime_cgroup_scheduler_strict_gates_and_resource_caps_unchanged"] = "PASS"
    expected_workflow = (old/"replay.yml").read_text().replace("hosted-lean-bridges-v5","hosted-lean-bridges-v6")
    assert (p/"replay.yml").read_text() == expected_workflow
    workflow = yaml.load(expected_workflow,Loader=yaml.BaseLoader)
    remote = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v6"
    paths = [".github/workflows/c3333-independent-bridges.yml"]+[remote+"/"+name for name in ["run_hosted.py","run_hosted.sh","helper-request.json"]]
    paths += [remote+"/"+m["source"] for m in request["modules"]]
    paths += [remote+"/reference/"+name for name in ["pinned-statement.lean","lake-manifest.json"]]
    assert workflow["on"]["push"]["paths"] == paths and len(paths) == 18
    assert workflow["on"]["push"]["branches"] == ["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert request["publication"]["remote_packet"] == remote
    assert workflow["permissions"] == {"contents":"read"}
    checks["workflow_only_prefix_changed_eighteen_exact_paths_same_finalizer"] = "PASS"
    prov = json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name; assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"]; assert f.stat().st_size == row["bytes"] and sha(f) == row["sha256"]
    assert manifest_check(old)["sha256"] == BASE_MANIFEST
    assert manifest_check(source)["sha256"] == PATTERN_MANIFEST
    assert (p/"reference/runtime-v5-MANIFEST.json").read_bytes() == (old/"MANIFEST.json").read_bytes()
    assert (p/"reference/pattern-v4-MANIFEST.json").read_bytes() == (source/"MANIFEST.json").read_bytes()
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["provenance_protected_manifests_and_privacy_guard"] = "PASS"
    manifest = manifest_check(p) if args.check_manifest else None
    result = {"status":"BRIDGES_V6_FOCUSED_STATIC_PASS_PATTERN_UNCOMPILED","packet_revision":6,
              "module_count":12,"theorem_count":191,"historical_new_theorem_count":138,
              "historical_dependency_theorem_count":53,"previous_exact_reports":165,"pending_exact_reports":26,
              "request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),
              "workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":manifest,
              "kernel_checked":False,"lean_executed":False,"historical_controls_rerun":False,
              "network_requests":0,"git_writes":0,"hosted_jobs_started":0,
              "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output: args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__": main()
