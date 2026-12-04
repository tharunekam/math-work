"""Check the isolated revision-2 request against its actual failed predecessor."""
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

sys.dont_write_bytecode=True
P=Path(__file__).resolve().parent.parent
ROOT=P.parent
B=ROOT/"hosted-lean-pattern-transpose-pair-v1"
S=ROOT/"c3333-pattern-adjacent-pair-fallback-v2"
BASE_MF="bfde392e26dab41d025fa0980df9ed7fbdc5db378b851057c83069692098da38"
RAW="150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6"
INT="160cb0854d529dcc8424a71eef2b724fb4796a991e2b7c420dee2b259337a5df"
LRAW="dddecee91dfdaa2a8e97f8655f7be8aeb190f5fe220df9021296332aa161a7af"
SLICE="PatternTransposePairSliceReview"


def meta(f):
    b=f.read_bytes()
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}


def read(f):
    return json.loads(f.read_bytes())


def manifest(folder,pin=None):
    mf=folder/"MANIFEST.json"
    if pin:assert meta(mf)["sha256"]==pin
    names=set()
    for row in read(mf)["files"]:
        rel=Path(row["path"])
        assert not rel.is_absolute() and ".." not in rel.parts and str(rel) not in names
        names.add(str(rel))
        f=folder/rel
        assert f.is_file() and not f.is_symlink() and meta(f)=={k:row[k] for k in ("bytes","sha256")}
    assert names|{"MANIFEST.json"}=={str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}
    return meta(mf)


def check():
    req=read(P/"helper-request.json")
    base=read(B/"helper-request.json")
    manifest(B,BASE_MF)
    manifest(S,req["repair_source_manifest_sha256"])
    assert req["packet_kind"]==base["packet_kind"]=="hosted_pattern_transpose_pair" and req["packet_revision"]==2
    assert req["diagnostic_only"] and req["new_mathematical_credit"]==0 and req["full_pattern_module_checked"] is False
    assert req["new_modules_kernel_checked"] is False and req["full_pattern_reports_still_required"]==26 and req["full_bridge_reports_still_required"]==191
    assert req["total_theorem_count"]==69 and req["new_theorem_count"]==1 and req["dependency_theorem_count"]==68
    assert req["pins"]==base["pins"] and req["resource_policy"]==base["resource_policy"]
    assert req["previous_dependency_receipt"]==base["previous_dependency_receipt"] and req["previous_post12_failure"]==base["previous_post12_failure"]
    assert req["publication"]=={**base["publication"],"remote_packet":base["publication"]["remote_packet"].replace(B.name,P.name)}
    old,new=base["modules"][-1],req["modules"][-1]
    assert req["modules"][:-1]==base["modules"][:-1] and old["declarations"]==new["declarations"]==["Packing35."+SLICE+".pattern_transpose"]
    assert old["imports"]==new["imports"]==new["local_imports"]==["PatternPrefixLReview"]
    assert new["sha256"]=="f5f1747b8314eef11d0ef964c3895b0656c3154ac4679f22ef944e87f38ecea1"
    assert (P/new["source"]).read_bytes()==(S/(SLICE+".lean")).read_bytes()
    view=read(S/"source-provenance.json")
    assert view["full_candidate_sha256"]==req["full_candidate_sha256"]=="8f147b0d4d837f4aff8799b794325ee59729f0a0352822edb9c6860d00dc506d"
    assert req["independent_source_review_sha256"]==meta(S/"SOURCE-REVIEW.json")["sha256"]
    for f in ["run_hosted.sh","reference/lake-manifest.json","reference/pinned-statement.lean","review/A214294IndependentHelperAudit.lean"]+[m["source"] for m in req["modules"][:-1]]:
        assert (P/f).read_bytes()==(B/f).read_bytes()
    lraw=read(B/"reference/l8-receipt.json")
    lint=read(B/"reference/l8-integrity.json")
    lrec=read(B/"reference/l8-recovery.json")
    assert LRAW==meta(B/"reference/l8-receipt.json")["sha256"]==lint["raw_receipt_sha256"]==lrec["receipt_sha256"]
    assert lrec["passed"] and len(lrec["gates"])==23 and all(v is True for v in lrec["gates"].values())
    assert lraw["helper_check_passed"] and lint["integrity_passed"] and lraw["observed_axiom_report_count"]==68
    first=[n for m in req["modules"][:-1] for n in m["declarations"]]
    assert first==lraw["compile_ledger"]["audit_theorem_names"] and set(lraw["axioms"])==set(first)
    obs=ROOT/"bridge-observations/47304422226"
    ref=P/"reference"
    for label,file in [("failed-receipt","recovered/research-helper-receipt.json"),("recovery","recovered/receipt-readback.json"),
                       ("identity","expected-identity.json"),("integrity","artifact-integrity.json")]:
        assert (ref/("v1-"+label+".json")).read_bytes()==(obs/file).read_bytes()
    actual=read(ref/"v1-failed-receipt.json")
    rec=read(ref/"v1-recovery.json")
    integ=read(ref/"v1-integrity.json")
    assert meta(ref/"v1-failed-receipt.json")["sha256"]==RAW==rec["receipt_sha256"]==integ["raw_receipt_sha256"]
    assert meta(ref/"v1-integrity.json")["sha256"]==INT and integ["integrity_passed"]
    assert rec["passed"] is False and rec["expected_identity"]==read(ref/"v1-identity.json") and len(rec["gates"])==23
    assert rec["run_id"]==integ["run_id"]==47304422226 and rec["job_id"]==144943697456
    assert actual["evidence_commit"]==rec["commit"]==integ["commit"]=="92fe3b881d9dd82cc546dffa28920de1ab921823"
    assert (ref/"v1-request.json").read_bytes()==(B/"helper-request.json").read_bytes()
    assert actual["request_sha256"]==rec["input_sha256"]["request"]==meta(B/"helper-request.json")["sha256"]
    assert actual["helper_check_passed"] is False and actual["pinned_inputs_verified"] and actual["diagnostic_audit_scope"]=="successful_modules_only"
    assert actual["theorem_count"]==69 and actual["observed_axiom_report_count"]==integ["axiom_report_count"]==68
    assert actual["diagnostic_failed_modules"]==integ["failed_modules"]==[SLICE] and not actual["diagnostic_skipped_modules"]
    assert actual["compile_ledger"]["audit_theorem_names"]==first and set(actual["axioms"])==set(first)
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in actual["axioms"].values())
    regs=actual["compile_ledger"]["modules"]
    assert all(row["source_sha256"]==m["sha256"] and row["module"]==m["name"] for row,m in zip(regs,base["modules"],strict=True))
    assert all(row["kernel_compile_success"] for row in regs[:-1]) and regs[-1]["kernel_compile_success"] is False
    row=regs[-1]
    assert row["exit_code"]==1 and row["elapsed_seconds"]==5.604676583000014 and row["stopped_for"] is None
    assert row["cgroup_memory_events_before"]==row["cgroup_memory_events_after"] and "oom_kill 0\n" in row["cgroup_memory_events_after"]
    err,=row["compiler_errors"]
    assert err["pos"]=={"line":62,"column":14} and "ih rest bound tail" in err["data"] and "(a :: b :: rest)[2 * k + 2]" in err["data"]
    expected=(B/"run_hosted.py").read_text()
    for a,b in ((old["sha256"],new["sha256"]),("PACKET_REVISION = 1","PACKET_REVISION = 2"),
                ("Expected the isolated Pattern transpose-pair diagnostic v1 request","Expected the isolated Pattern transpose-pair diagnostic v2 request")):
        assert expected.count(a)==1
        expected=expected.replace(a,b,1)
    assert expected==(P/"run_hosted.py").read_text()
    assert (P/"replay.yml").read_text()==(B/"replay.yml").read_text().replace(B.name,P.name)
    wf=yaml.load((P/"replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert len(wf["on"]["push"]["paths"])==10 and wf["concurrency"]["cancel-in-progress"]=="false"
    for f in P.rglob("*.py"):ast.parse(f.read_text())
    for f in P.rglob("*.json"):read(f)
    for f in P.rglob("*"):
        if f.is_file():assert f.suffix not in {".zip",".gz"} and not re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes())
    subprocess.run(["bash","-n",str(P/"run_hosted.sh")],check=True,timeout=10)
    spec=importlib.util.spec_from_file_location("sealed_transpose_pair_v2",P/"run_hosted.py")
    driver=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    assert driver.request(P)==req and driver.audit_source(req)==(P/"review/A214294IndependentHelperAudit.lean").read_text()
    assert driver.ORIGINAL_MODULES==["Geometry35"] and list(driver.MODULE_SECONDS.values())==[480,300,180,180]
    assert (driver.COMPILE_SECONDS,driver.AUDIT_SECONDS)==(1500,180)
    return {"status":"STATIC_PASS","checks":["sealed_source_and_runtime_predecessor","exact_three_accepted_L8_modules_and_68_reports",
        "genuine_68_of_69_partial_audit_and_single_compiler_error","exact_source_repair_and_public_inventory",
        "runtime_three_metadata_replacements_and_workflow_prefix_only","all_4_modules_69_reports_and_unchanged_limits","text_only"],"module_count":4,
        "theorem_count":69,"accepted_dependency_reports":68,"new_diagnostic_reports":1,"new_mathematical_credit":0,"full_pattern_reports_still_required":26,
        "full_bridge_reports_still_required":191,"source_kernel_checked":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path)
    p.add_argument("--check-manifest",action="store_true")
    a=p.parse_args()
    res=check()
    if a.check_manifest:res["manifest_checked"]=manifest(P)
    msg=json.dumps(res,indent=2)+"\n"
    if a.output:a.output.write_text(msg)
    print(msg,end="")
