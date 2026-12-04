#!/usr/bin/env python3
"""Verify the isolated transpose repair, both genuine prior results and the full runtime delta."""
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
PACKET = Path(__file__).resolve().parent.parent
ROOT = PACKET.parent
POST = ROOT / "hosted-lean-pattern-post12-v1"
L8 = ROOT / "hosted-lean-pattern-symbolic-prefix-v2"
SOURCE = ROOT / "c3333-pattern-adjacent-pair-fallback-v1"
SLICE = "PatternTransposePairSliceReview"
SLICE_PIN = "5e89165a0889d0417e9ac8656a4a79caee0d0e7c728be68d66a5f402e953658b"
FULL_PIN = "9631bb6f46f82500ae69a73870d7d16ad546bcd1417a28a940d1854088a71192"
FULL_OLD_PIN = "cd45b005755ffb61a1978202db826100503360cd41fc8adb7ab871d017c13265"
L8_RAW = "dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af"
FAIL_RAW = "e16ecfd16baf971ff6be564b061090f28a96af1d1d3b64d1ea0cd2ce00b20bf4"


def read(file):
    return json.loads(file.read_bytes())


def meta(file):
    data = file.read_bytes()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}


def manifest(folder, pin=None):
    f = folder/"MANIFEST.json"
    if pin:
        assert meta(f)["sha256"] == pin
    seen = set()
    for row in read(f)["files"]:
        rel = Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and str(rel) not in seen
        seen.add(str(rel))
        file = folder/rel
        assert file.is_file() and not file.is_symlink() and meta(file) == {k:row[k] for k in ["bytes","sha256"]}
    assert seen | {"MANIFEST.json"} == {str(p.relative_to(folder)) for p in folder.rglob("*") if p.is_file()}
    return meta(f)


def check():
    ref = PACKET/"reference"
    r = read(PACKET/"helper-request.json")
    manifest(POST,"10662fc0d458379a32efd26fb21136022afb74127910ca685d8e2200d4cf9a29")
    manifest(L8,"500a38b46d69eabc4aa0db252962413efe9a285d7d41004af856fca7db6372c9")
    manifest(SOURCE,r["repair_source_manifest_sha256"])
    for path in PACKET.rglob("*.py"):
        ast.parse(path.read_text())
    for path in PACKET.rglob("*.json"):
        read(path)
    subprocess.run(["bash","-n",str(PACKET/"run_hosted.sh")],check=True,timeout=10)
    spec=importlib.util.spec_from_file_location("pair_diagnostic_driver",PACKET/"run_hosted.py")
    driver=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    assert driver.request(PACKET) == r
    assert r["packet_kind"] == "hosted_pattern_transpose_pair" and r["packet_revision"] == 1
    assert r["diagnostic_only"] and r["full_pattern_module_checked"] is False and r["new_mathematical_credit"] == 0
    assert r["full_pattern_reports_still_required"] == 26 and r["full_bridge_reports_still_required"] == 191
    mods=r["modules"]
    assert [m["name"] for m in mods] == ["Geometry35","PhysicalSymmetry35Review","PatternPrefixLReview",SLICE]
    assert [len(m["declarations"]) for m in mods] == [23,37,8,1]
    assert [r[k] for k in ["total_theorem_count","dependency_theorem_count","new_theorem_count"]] == [69,68,1]
    assert driver.ORIGINAL_MODULES == ["Geometry35"]
    allowed={"propext","Classical.choice","Quot.sound"}
    assert driver.ALLOWED_AXIOMS == allowed
    checks=["source_manifests_and_pinned_request"]
    for label,parent,run,job,head,pin,ok,count in [
        ("l8",L8,47296906916,144918585170,"bb287f39c9347eebc77febb8d43ddbe2cc3eb8dd",L8_RAW,True,68),
        ("post12",POST,47302215644,144936314632,"321e000a60b88542c8bc4ea23539cc860f6d9756",FAIL_RAW,False,72)]:
        obs=ROOT/"bridge-observations"/str(run)
        for tag,entry in [("receipt","recovered/research-helper-receipt.json"),("recovery","recovered/receipt-readback.json"),
                          ("integrity","artifact-integrity.json"),("identity","expected-identity.json")]:
            assert (ref/(label+"-"+tag+".json")).read_bytes() == (obs/entry).read_bytes()
        raw=read(ref/(label+"-receipt.json"))
        rec=read(ref/(label+"-recovery.json"))
        integ=read(ref/(label+"-integrity.json"))
        assert meta(ref/(label+"-receipt.json"))["sha256"] == rec["receipt_sha256"] == integ["raw_receipt_sha256"] == pin
        assert raw["helper_check_passed"] is ok and raw["kernel_compile_success"] is ok and integ["hosted_helper_check_passed"] is ok
        assert raw["evidence_commit"] == rec["commit"] == integ["commit"] == head and raw["pinned_inputs_verified"] and raw["pins"] == r["pins"]
        assert rec["run_id"] == integ["run_id"] == run and rec["job_id"] == job and rec["expected_identity"] == read(ref/(label+"-identity.json"))
        assert rec["passed"] is ok and len(rec["gates"]) == 23 and all(rec["gates"].values()) is ok
        assert integ["integrity_passed"] and integ["exact_console_receipt_matches_artifact"] and integ["compile_ledger_exactly_matches"]
        assert integ["request_driver_shell_match_frozen_packet"] and integ["all_source_and_stdout_stderr_hashes_match"] and integ["all_successful_olean_hashes_match"]
        assert raw["observed_axiom_report_count"] == count == integ["axiom_report_count"] and all(set(ax)<=allowed for ax in raw["axioms"].values())
        prior=read(parent/"helper-request.json")
        assert meta(parent/"helper-request.json")["sha256"] == raw["request_sha256"] == rec["input_sha256"]["request"]
        assert (ref/(label+"-request.json")).read_bytes() == (parent/"helper-request.json").read_bytes()
        ledger=raw["compile_ledger"]
        assert ledger["audit"]["kernel_compile_success"] and ledger["all_modules_compiled"] is ok and len(ledger["modules"]) == len(prior["modules"])
        scope="all_modules" if ok else "successful_modules_only"
        assert raw["diagnostic_audit_scope"] == ledger["audit_scope"] == integ["audit_scope"] == scope
        expected=[]
        for m,row in zip(prior["modules"],ledger["modules"],strict=True):
            assert row["module"] == m["name"] and row["source_sha256"] == raw["source_sha256"][m["name"]] == m["sha256"]
            if row["kernel_compile_success"]:
                assert row["exit_code"] == 0 and row["stopped_for"] is None and row["olean_sha256"]
                expected.extend(m["declarations"])
        assert set(raw["axioms"]) == set(expected) and ledger["audit_theorem_names"] == expected
        if ok:
            assert (raw["module_count"],raw["theorem_count"],len(set(expected))) == (3,68,68)
            for m,old in zip(mods[:3],prior["modules"],strict=True):
                assert all(m[k]==old[k] for k in ["name","source","sha256","bytes","imports","local_imports","declarations"])
                assert (PACKET/m["source"]).read_bytes() == (parent/old["source"]).read_bytes()
        else:
            assert (raw["module_count"],raw["theorem_count"]) == (7,73)
            assert raw["diagnostic_failed_modules"] == integ["failed_modules"] == ["PatternTransposeSliceReview"]
            assert raw["diagnostic_skipped_modules"] == integ["skipped_modules"] == []
            slices=ledger["modules"][3:]
            assert [x["kernel_compile_success"] for x in slices] == [True,False,True,True]
            failed=slices[1]
            assert failed["source_sha256"] == "c1fcf43bfa5de58d359f69226133fa6f34b3b4238549093d189ae49d9b05676a"
            assert failed["exit_code"] == -9 and failed["stopped_for"] is None and failed["compiler_errors"] == []
            assert failed["elapsed_seconds"] == 21.017402024000035 and failed["timeout_seconds"] == 180
            assert "oom_kill 0\n" in failed["cgroup_memory_events_before"] and "oom_kill 1\n" in failed["cgroup_memory_events_after"]
            assert integ["zip_sha256"] == "44d3f4aa6bdb093dc24f62a44d5ede6bda1b3717c4d6147cd035dbff64cfa820"
    checks.extend(["accepted_L8_exact_3_68_and_23_recovery_gates",
                   "actual_post12_72_of_73_single_transpose_OOM_siblings_accepted"])
    src=PACKET/mods[-1]["source"]
    assert src.read_bytes() == (SOURCE/(SLICE+".lean")).read_bytes() and meta(src)["sha256"] == SLICE_PIN
    assert mods[-1]["local_imports"] == mods[-1]["imports"] == ["PatternPrefixLReview"]
    target="Packing35."+SLICE+".pattern_transpose"
    assert driver.source_policy(src)["declared_theorems"] == mods[-1]["declarations"] == [target]
    assert re.findall(r"^#print axioms (\w+)$",src.read_text(),re.M) == ["pattern_transpose"]
    assert not re.search(r"hasMissing|row_not_fixed|theorem pattern_no_fixed",src.read_text())
    full=(SOURCE/"PatternNormalization35Review.lean").read_bytes()
    assert hashlib.sha256(full).hexdigest() == FULL_PIN
    old=(ROOT/"hosted-lean-bridges-v8/derived/PatternNormalization35Review.lean").read_bytes()
    assert hashlib.sha256(old).hexdigest()==FULL_OLD_PIN
    a=old.index(b"theorem pattern_transpose :")
    b=old.index(b"#check pattern_transpose",a)
    assert full.startswith(old[:a]) and full.endswith(old[b:])
    assert re.findall(rb"^theorem (\w+)",full,re.M) == re.findall(rb"^theorem (\w+)",old,re.M)
    assert re.findall(rb"^#print axioms (\w+)",full,re.M) == re.findall(rb"^#print axioms (\w+)",old,re.M)
    body=src.read_bytes().split(("namespace Packing35."+SLICE+"\n").encode(),1)[1]
    body=body[:body.index(b"#check pattern_transpose")].strip()
    assert body in full
    checks.append("one_new_private_support_block_and_original_no_fixed_bytes_retained")
    names=[n for m in mods for n in m["declarations"]]
    audit=driver.audit_source(r)
    assert len(names)==len(set(names))==69 and audit == (PACKET/"review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^#print axioms (\S+)$",audit,re.M)==names
    assert (driver.COMPILE_SECONDS,driver.AUDIT_SECONDS)==(1500,180)
    assert list(driver.MODULE_SECONDS.values())==[480,300,180,180]
    assert (PACKET/"run_hosted.sh").read_bytes()==(POST/"run_hosted.sh").read_bytes()
    assert "--memory 6g --cpus 2" in (PACKET/"run_hosted.sh").read_text()
    changes=read(PACKET/"review/runtime-delta.json")
    expected=(POST/"run_hosted.py").read_text()
    for left,right in changes.items():
        assert expected.count(left)==1
        expected=expected.replace(left,right,1)
    assert expected==(PACKET/"run_hosted.py").read_text()
    def normalized(text):
        tree=ast.parse(text)
        keys={"MODULE_HASHES","MODULE_IMPORTS","MODULE_SECONDS","PACKET_KIND","THEOREM_COUNT","NEW_THEOREM_COUNT"}
        for node in tree.body:
            if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in keys:
                node.value=ast.Constant("changed inventory")
        for node in ast.walk(tree):
            if isinstance(node,ast.Dict):
                for i,key in enumerate(node.keys):
                    if isinstance(key,ast.Constant) and key.value=="limitations":node.values[i]=ast.Constant("scope")
            if isinstance(node,ast.Constant) and isinstance(node.value,str) and node.value.startswith(("Expected the isolated ","Expected exactly ")):
                node.value="inventory validation label"
        return ast.dump(tree)
    assert normalized(expected) == normalized((POST/"run_hosted.py").read_text())
    wf=(PACKET/"replay.yml").read_text()
    base=(POST/"replay.yml").read_text().replace(POST.name,PACKET.name)
    remote=r["publication"]["remote_packet"]
    four="".join("      - "+remote+"/"+m["source"]+"\n" for m in read(POST/"helper-request.json")["modules"][3:])
    assert base.count(four)==1
    assert wf==base.replace(four,"      - "+remote+"/"+mods[-1]["source"]+"\n",1)
    parsed=yaml.load(wf,Loader=yaml.BaseLoader)
    assert len(parsed["on"]["push"]["paths"])==10 and parsed["name"]=="C3333 Pattern prefix diagnostics"
    assert parsed["concurrency"]=={"group":"c3333-pattern-prefix-53e3f53c6189","cancel-in-progress":"false"}
    checks.append("whole_runtime_ast_and_executable_diff_same_4_69_strict_audit_and_resource_caps")
    for f in PACKET.rglob("*"):
        if f.is_file():
            assert f.suffix not in {".zip",".gz"} and not re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes())
    checks.append("owned_workflow_ten_exact_trigger_paths_and_text_only_inputs")
    return {"status":"STATIC_PASS","checks":checks,"module_count":4,"theorem_count":69,
            "accepted_dependency_reports":68,"new_diagnostic_reports":1,"new_mathematical_credit":0,
            "full_pattern_reports_still_required":26,"full_bridge_reports_still_required":191,"source_kernel_checked":False,
            "hosted_job_started":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--check-manifest",action="store_true")
    args=ap.parse_args()
    result=check()
    if args.check_manifest:result["manifest_checked"]=manifest(PACKET)
    text=json.dumps(result,indent=2)+"\n"
    if args.output:args.output.write_text(text)
    print(text,end="")
