#!/usr/bin/env python3
"""Focused offline V5 delta and evidence checks; no Lean, solver, network or launch."""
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
BASE_MANIFEST = "8527ef2e7084075e5c9864f266e069b03c9775055aff956fa8018ea34dc811fe"
PATTERN_MANIFEST = "d0f1438755063475feb4a2eaf2897531e91a6a0cfa92364d865fd70d15346ba0"
OLD_PATTERN = "edecf966208d136bc33127c89062fd1e220c63fcc13d9ab2012b13e0326ad8b9"
NEW_PATTERN = "43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162"
FAILURE = "54da1d75fb2f0567a49c8c397649695ffe464a918b3aea1ea5339c0c39c5e762"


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


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output", type=Path)
    ap.add_argument("--check-manifest", action="store_true")
    args = ap.parse_args()
    p = args.packet.resolve()
    w = p.parent
    old = w / "hosted-lean-bridges-v4"
    source = w / "c3333-pattern-normalization-review-v3"
    checks = {}
    for f in p.rglob("*.py"): ast.parse(f.read_text(), filename=str(f))
    for f in p.rglob("*.json"): json.loads(f.read_text())
    subprocess.run(["bash", "-n", str(p / "run_hosted.sh")], check=True, timeout=15)
    checks["python_json_shell_syntax"] = "PASS"
    spec = importlib.util.spec_from_file_location("v5_focused_driver", p / "run_hosted.py")
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    request = driver.request(p)
    before = json.loads((old / "helper-request.json").read_text())
    assert request["packet_kind"] == "hosted_lean_bridges" and request["packet_revision"] == 5
    assert (driver.THEOREM_COUNT, driver.NEW_THEOREM_COUNT, driver.DEPENDENCY_THEOREM_COUNT) == (189,136,53)
    assert [len(m["declarations"]) for m in request["modules"]] == [23,7,7,3,8,5,11,6,37,42,16,24]
    assert request["previously_checked_exact_module_count"] == 11
    assert request["previously_checked_exact_report_count"] == 165 and request["reports_pending_corrected_sources"] == 24
    assert request["pins"] == before["pins"] == driver.PINS
    assert request["hosted_job_started"] is False and request["new_modules_kernel_checked"] is False
    assert driver.ORIGINAL_MODULES == ["Geometry35","Sinz35","Encoding35"]
    assert driver.ALLOWED_AXIOMS == {"propext","Classical.choice","Quot.sound"}
    for a,b in zip(request["modules"],before["modules"],strict=True):
        for key in ["name","source","declarations","imports","local_imports"]: assert a[key] == b[key]
        assert (p/a["source"]).read_bytes() == (w/a["local_review_source"]).read_bytes()
        if a["name"] != "PatternNormalization35Review":
            assert (p/a["source"]).read_bytes() == (old/b["source"]).read_bytes()
    assert len(request["modules"]) == 12
    checks["same_twelve_modules_189_statements_imports_policy_and_pins"] = "PASS"
    checks["eleven_successful_source_bytes_preserved"] = "PASS"
    pat = p / "derived/PatternNormalization35Review.lean"
    assert sha(pat) == NEW_PATTERN and pat.stat().st_size == 34580
    assert pat.read_bytes() == (source / pat.name).read_bytes()
    old_code = driver.lean_code((old/"derived/PatternNormalization35Review.lean").read_text())
    new_code = driver.lean_code(pat.read_text())
    assert len(re.findall(r"\bdecide\s+\+kernel\b",new_code)) == 14
    assert " ".join(old_code.split()) == " ".join(re.sub(r"\bdecide\s+\+kernel\b","decide",new_code).split())
    assert re.findall(r"^#check (.+)$",new_code,re.M) == re.findall(r"^#check (.+)$",old_code,re.M)
    assert len(re.findall(r"^#print axioms (.+)$",new_code,re.M)) == 24
    assert sha(p/"reference/Lean-Elab-Tactic-Decide.lean") == "99e84ce67778157e77d7261aa25b64ed72da16e9d1f60031cf2aa26f5ea6ee68"
    checks["exact_fourteen_kernel_mode_changes_only_and_unchanged_diagnostics"] = "PASS"
    checks["pinned_tactic_source_and_frozen_pattern_copy"] = "PASS"
    audit = driver.audit_source(request)
    assert audit == (p/"review/A214294IndependentHelperAudit.lean").read_text()
    assert audit == (old/"review/A214294IndependentHelperAudit.lean").read_text()
    assert len(re.findall(r"^#print axioms ",audit,re.M)) == 189
    checks["identical_full_audit_source"] = "PASS"
    raw = p/"reference/failed-v4-helper-receipt.json"
    assert sha(raw) == FAILURE and raw.stat().st_size == 55498
    r = json.loads(raw.read_text())
    assert r["helper_check_passed"] is False and r["pinned_inputs_verified"] is True
    assert r["request_sha256"] == sha(old/"helper-request.json")
    assert r["evidence_commit"] == "7262075ba324965594048b333ca6dc12f2a30f4e"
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
    assert failed["elapsed_seconds"] == 212.98909539599998
    counters = lambda text: {line.split()[0]:int(line.split()[1]) for line in text.splitlines()}
    a,b = counters(failed["cgroup_memory_events_before"]),counters(failed["cgroup_memory_events_after"])
    assert (a["max"],a["oom"],a["oom_kill"],b["max"],b["oom"],b["oom_kill"]) == (0,0,0,77,1,1)
    assert (p/"reference/failed-v4-PatternNormalization35Review.jsonl").read_bytes() == b""
    assert (p/"reference/failed-v4-PatternNormalization35Review.stderr.log").read_bytes() == b""
    integrity = json.loads((p/"reference/failed-v4-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"] == FAILURE
    assert integrity["zip_bytes"] == 2538158 and integrity["zip_sha256"] == "39eb03e450e70e94f41c1ac5a40f98399fff273b92bf2ff453141bec429043b3"
    checks["genuine_v4_failure_165_allowed_reports_and_oom_observations"] = "PASS"
    checks["actual_artifact_integrity_binding_and_empty_logs"] = "PASS"
    delta = json.loads((p/"review/update-map.json").read_text())
    expected_delta = {OLD_PATTERN:NEW_PATTERN,"PACKET_REVISION = 4":"PACKET_REVISION = 5",
                      "Expected the isolated hosted bridge v4 request":"Expected the isolated hosted bridge v5 request"}
    assert delta["driver_exact_replacements"] == expected_delta
    expected = (old/"run_hosted.py").read_text()
    for a,b in expected_delta.items(): assert expected.count(a) == 1; expected = expected.replace(a,b)
    assert (p/"run_hosted.py").read_text() == expected
    assert (p/"run_hosted.sh").read_bytes() == (old/"run_hosted.sh").read_bytes()
    assert driver.COMPILE_SECONDS == 1500 and driver.AUDIT_SECONDS == 180 and driver.MODULE_SECONDS["PatternNormalization35Review"] == 900
    assert driver.RESERVE_BYTES == 512*1024*1024
    checks["whole_driver_only_three_metadata_replacements"] = "PASS"
    checks["runtime_cgroup_scheduler_strict_gates_and_resource_caps_unchanged"] = "PASS"
    expected_workflow = (old/"replay.yml").read_text().replace("hosted-lean-bridges-v4","hosted-lean-bridges-v5")
    assert (p/"replay.yml").read_text() == expected_workflow
    workflow = yaml.load(expected_workflow,Loader=yaml.BaseLoader)
    remote = "verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v5"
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
    assert (p/"reference/runtime-v4-MANIFEST.json").read_bytes() == (old/"MANIFEST.json").read_bytes()
    assert (p/"reference/pattern-v3-MANIFEST.json").read_bytes() == (source/"MANIFEST.json").read_bytes()
    for f in p.rglob("*"):
        if f.is_file(): assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["provenance_protected_manifests_and_privacy_guard"] = "PASS"
    manifest = manifest_check(p) if args.check_manifest else None
    result = {"status":"BRIDGES_V5_FOCUSED_STATIC_PASS_PATTERN_UNCOMPILED","packet_revision":5,
              "module_count":12,"theorem_count":189,"historical_new_theorem_count":136,
              "historical_dependency_theorem_count":53,"previous_exact_reports":165,"pending_exact_reports":24,
              "request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),
              "workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":manifest,
              "kernel_checked":False,"lean_executed":False,"historical_controls_rerun":False,
              "network_requests":0,"git_writes":0,"hosted_jobs_started":0,
              "official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output: args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__ == "__main__": main()
