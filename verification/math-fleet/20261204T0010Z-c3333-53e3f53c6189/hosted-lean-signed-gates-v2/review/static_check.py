#!/usr/bin/env python3
"""Minimal offline signed V2 repair/packet checks; never invokes Lean or controls."""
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
OLD_SOURCE="0ca2fd74c7481a1b44dbc01059a00d81d94821e7ba9aa236bd6cace7e8d0adcc"
NEW_SOURCE="476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db"
FAILURE="6e6faefa2cecef689fae2c4e992142c8d33c0a27ca5d927474f7f7df2f88e056"


def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()


def manifest_check(p):
    m=json.loads((p/"MANIFEST.json").read_text());names=set()
    for row in m["files"]:
        rel=Path(row["path"]);assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in names
        names.add(row["path"]);f=p/rel
        assert f.is_file() and not f.is_symlink() and f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert {str(f.relative_to(p)) for f in p.rglob("*") if f.is_file()}==names|{"MANIFEST.json"}
    return {"sha256":sha(p/"MANIFEST.json"),"bound_files":len(names),"bound_bytes":sum(r["bytes"] for r in m["files"])}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet",type=Path,default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output",type=Path);ap.add_argument("--check-manifest",action="store_true")
    args=ap.parse_args();p=args.packet.resolve();w=p.parent
    old=w/"hosted-lean-signed-gates-v1";source=w/"c3333-signed-gate-assembly-review-v2";checks={}
    for f in p.rglob("*.py"):ast.parse(f.read_text(),filename=str(f))
    for f in p.rglob("*.json"):json.loads(f.read_text())
    subprocess.run(["bash","-n",str(p/"run_hosted.sh")],check=True,timeout=15)
    checks["python_json_shell_syntax"]="PASS"
    spec=importlib.util.spec_from_file_location("signed_v2_focused_driver",p/"run_hosted.py")
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    r=d.request(p);before=json.loads((old/"helper-request.json").read_text())
    assert r["packet_kind"]=="hosted_signed_gate_assembly" and r["packet_revision"]==2
    assert (d.THEOREM_COUNT,d.DEPENDENCY_THEOREM_COUNT,d.NEW_THEOREM_COUNT)==(54,43,11)
    assert [len(m["declarations"]) for m in r["modules"]]==[23,7,7,6,11]
    assert r["pins"]==before["pins"]==d.PINS and d.ORIGINAL_MODULES==["Geometry35","Sinz35","Encoding35"]
    assert d.ALLOWED_AXIOMS=={"propext","Classical.choice","Quot.sound"}
    for a,b in zip(r["modules"],before["modules"],strict=True):
        for k in ["name","source","imports","local_imports","declarations"]:assert a[k]==b[k]
        assert (p/a["source"]).read_bytes()==(w/a["local_review_source"]).read_bytes()
        if a["name"]!="SignedGateAssembly35Review":assert (p/a["source"]).read_bytes()==(old/b["source"]).read_bytes()
    assert len(r["modules"])==5 and r["hosted_job_started"] is False and r["new_modules_kernel_checked"] is False
    name="derived/SignedGateAssembly35Review.lean";a=(old/name).read_text();b=(p/name).read_text()
    old_expr="          rest.eval (fun i => literalValue assign (substitution i)))"
    new_expr="          CNF.Clause.eval (fun i => literalValue assign (substitution i)) rest)"
    assert a.count(old_expr)==1 and b==a.replace(old_expr,new_expr)
    assert sha(old/name)==OLD_SOURCE and sha(p/name)==NEW_SOURCE
    assert (p/name).read_bytes()==(source/"SignedGateAssembly35Review.lean").read_bytes()
    assert re.findall(r"^#print axioms (.+)$",a,re.M)==re.findall(r"^#print axioms (.+)$",b,re.M)
    audit=d.audit_source(r);assert audit==(p/"review/A214294IndependentHelperAudit.lean").read_text()==(old/"review/A214294IndependentHelperAudit.lean").read_text()
    checks["same_five_modules_54_statements_imports_pins_and_audit"]="PASS"
    checks["exact_one_line_repair_and_four_dependency_sources_unchanged"]="PASS"
    raw=p/"reference/failed-signed-v1-helper-receipt.json";assert sha(raw)==FAILURE and raw.stat().st_size==20622
    failure=json.loads(raw.read_text());assert failure["helper_check_passed"] is False and failure["pinned_inputs_verified"] is True
    assert failure["evidence_commit"]=="8f7fbbdefa7b5d1cae2e74b06d4c4b1324b174ef" and failure["request_sha256"]==sha(old/"helper-request.json")
    assert failure["diagnostic_failed_modules"]==["SignedGateAssembly35Review"] and failure["diagnostic_skipped_modules"]==[]
    assert failure["diagnostic_audit_scope"]=="successful_modules_only" and failure["observed_axiom_report_count"]==43
    assert failure["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows={row["module"]:row for row in failure["compile_ledger"]["modules"]}
    for m in r["modules"][:4]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"]==m["sha256"]
        assert all(n in failure["axioms"] and set(failure["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    errors=rows["SignedGateAssembly35Review"]["compiler_errors"]
    assert len(errors)==1 and errors[0]["pos"]["line"]==59 and "List.eval" in errors[0]["data"]
    integrity=json.loads((p/"reference/failed-signed-v1-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==FAILURE
    assert integrity["zip_bytes"]==919357 and integrity["zip_sha256"]=="683c47a97d725d5b9aab63e578d6424916f025745d661a5c26ec53d89ceb91c0"
    checks["genuine_false_receipt_one_error_and_43_allowed_dependency_reports"]="PASS"
    checks["actual_artifact_integrity_reference"]="PASS"
    delta={OLD_SOURCE:NEW_SOURCE,"PACKET_REVISION = 1":"PACKET_REVISION = 2","Expected the isolated signed gate assembly v1 request":"Expected the isolated signed gate assembly v2 request"}
    assert json.loads((p/"review/update-map.json").read_text())["driver_exact_replacements"]==delta
    expected=(old/"run_hosted.py").read_text()
    for a,b in delta.items():assert expected.count(a)==1;expected=expected.replace(a,b)
    assert (p/"run_hosted.py").read_text()==expected and (p/"run_hosted.sh").read_bytes()==(old/"run_hosted.sh").read_bytes()
    assert d.COMPILE_SECONDS==1500 and d.AUDIT_SECONDS==180 and d.MODULE_SECONDS["SignedGateAssembly35Review"]==300
    assert d.RESERVE_BYTES==512*1024*1024
    checks["whole_driver_only_three_metadata_changes_same_strict_gates_and_caps"]="PASS"
    expected=(old/"replay.yml").read_text().replace("hosted-lean-signed-gates-v1","hosted-lean-signed-gates-v2")
    assert (p/"replay.yml").read_text()==expected
    workflow=yaml.load(expected,Loader=yaml.BaseLoader);remote="verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-signed-gates-v2"
    paths=[".github/workflows/c3333-signed-gates.yml"]+[remote+"/"+n for n in ["run_hosted.py","run_hosted.sh","helper-request.json"]]
    paths += [remote+"/"+m["source"] for m in r["modules"]]+[remote+"/reference/"+n for n in ["pinned-statement.lean","lake-manifest.json"]]
    assert workflow["on"]["push"]["paths"]==paths and len(paths)==11 and r["publication"]["remote_packet"]==remote
    assert workflow["on"]["push"]["branches"]==["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"]["group"]=="c3333-signed-gates-53e3f53c6189" and workflow["permissions"]=={"contents":"read"}
    checks["workflow_prefix_only_eleven_exact_paths_same_finalizer_and_group"]="PASS"
    prov=json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name;assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"];assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert manifest_check(old)["sha256"]=="8efe3f91a860e063d9e617790e4028a7408535aaad7b117927f206162a18dd4c"
    assert manifest_check(source)["sha256"]=="cb23eb0ee1acb991dd4ab2981e06c806fc9db625781cb92ef790801a82e3f308"
    assert sha(w/"hosted-lean-bridges-v5/MANIFEST.json")=="70edc815d0819e28b97fc52a8186b02578460551c3d66f3c43e807b6a4288e63"
    for f in p.rglob("*"):
        if f.is_file():assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["frozen_provenance_and_manifests_v5_untouched"]="PASS"
    result={"status":"SIGNED_V2_FOCUSED_STATIC_PASS_REPAIR_UNCOMPILED","packet_revision":2,"module_count":5,"theorem_count":54,"dependency_theorem_count":43,"new_theorem_count":11,
            "request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),"workflow_sha256":sha(p/"replay.yml"),"checks":checks,
            "manifest_checked":manifest_check(p) if args.check_manifest else None,"lean_executed":False,"kernel_checked":False,"controls_rerun":False,"network_requests":0,"git_writes":0,"hosted_jobs_started":0,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
