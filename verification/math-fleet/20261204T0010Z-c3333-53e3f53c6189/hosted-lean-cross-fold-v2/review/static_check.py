#!/usr/bin/env python3
"""Offline CrossFold V2 assembly and genuine accepted-dependency gate checks."""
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
NAMES=["Geometry35","Sinz35","Encoding35","CounterGates35Review","SignedGateAssembly35Review","WeightedNetwork35Review","CrossExtension35Review","CrossFold35Review"]


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def snapshot_check(folder,filename="MANIFEST.json"):
    value=json.loads((folder/filename).read_text());names=set()
    for row in value["files"]:
        rel=Path(row["path"]);assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in names
        names.add(row["path"]);f=folder/rel
        assert f.is_file() and not f.is_symlink() and f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}==names|{filename}
    return {"sha256":sha(folder/filename),"bound_files":len(names),"bound_bytes":sum(row["bytes"] for row in value["files"])}


def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet",type=Path,default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output",type=Path);ap.add_argument("--check-manifest",action="store_true")
    args=ap.parse_args();p=args.packet.resolve();w=p.parent;old=w/"hosted-lean-cross-fold-v1";weighted=w/"hosted-lean-weighted-network-v4";source=w/"c3333-cross-fold-preparation-v1";checks={}
    for f in p.rglob("*.py"):ast.parse(f.read_text(),filename=str(f))
    for f in p.rglob("*.json"):json.loads(f.read_text())
    subprocess.run(["bash","-n",str(p/"run_hosted.sh")],check=True,timeout=15)
    checks["python_json_shell_syntax"]="PASS"
    d=load_module("cross_fold_v2_driver",p/"run_hosted.py");r=d.request(p)
    before=json.loads((old/"helper-request.json").read_text());wr=json.loads((weighted/"helper-request.json").read_text())
    assert d.MODULES==NAMES and [len(m["declarations"]) for m in r["modules"]]==[23,7,7,6,11,11,9,13]
    assert (d.THEOREM_COUNT,d.DEPENDENCY_THEOREM_COUNT,d.NEW_THEOREM_COUNT)==(87,74,13)
    assert r["packet_kind"]=="hosted_cross_fold" and r["packet_revision"]==2
    assert r["pins"]==before["pins"]==wr["pins"]==d.PINS and d.ALLOWED_AXIOMS=={"propext","Classical.choice","Quot.sound"}
    assert d.ORIGINAL_MODULES==["Geometry35","Sinz35","Encoding35"]
    assert r["new_modules_kernel_checked"] is False and r["hosted_job_started"] is False
    assert (r["currently_accepted_unique_modules"],r["currently_accepted_unique_reports"],r["pending_fold_reports"])==(7,74,13)
    for m,prior in zip(r["modules"],before["modules"],strict=True):
        for key in ["name","source","imports","local_imports","declarations"]:assert m[key]==prior[key]
        assert (p/m["source"]).read_bytes()==(w/m["local_review_source"]).read_bytes()
        if m["name"]!="WeightedNetwork35Review":assert (p/m["source"]).read_bytes()==(old/prior["source"]).read_bytes()
        if m["name"] in d.ORIGINAL_MODULES:
            for key in ["original_path","source_commit","source_repository"]:assert m[key]==prior[key]
    for m,prior in zip(r["modules"][:6],wr["modules"],strict=True):
        for key in ["name","bytes","sha256","declarations","imports","local_imports"]:assert m[key]==prior[key]
        assert (p/m["source"]).read_bytes()==(weighted/prior["source"]).read_bytes()
    audit=d.audit_source(r);assert audit==(p/"review/A214294IndependentHelperAudit.lean").read_text()==(old/"review/A214294IndependentHelperAudit.lean").read_text()
    all_names=[n for m in r["modules"] for n in m["declarations"]]
    assert len(all_names)==len(set(all_names))==87 and re.findall(r"^#print axioms (\S+)$",audit,re.M)==all_names
    checks["exact_eight_module_87_name_topological_closure_and_full_audit"]="PASS"
    checks["original_three_authentication_and_all_seven_dependency_source_pins"]="PASS"
    fold=p/"derived/CrossFold35Review.lean"
    assert fold.stat().st_size==10994 and sha(fold)=="b39f734c8a527510a1dca690774eeda7292a20b357edabe24f6c5568f5cc8735"
    assert fold.read_bytes()==(source/"CrossFold35Review.lean").read_bytes()
    fm=json.loads((source/"MANIFEST.json").read_text());assert fm["theorems"]==r["modules"][-1]["declarations"] and fm["imports"]==r["modules"][-1]["imports"]
    assert re.search(r"\bset_option\b",d.lean_code(fold.read_text())) is None
    assert sha(p/"reference/fold-source-SOURCE_REVIEW.json")=="3baf9bc08dafd639fcb6b7c95a13b98057f9257dd1756d2f5c8b46a1d7a74e81"
    checks["unchanged_frozen_fold_13_statements_source_review_and_no_option_override"]="PASS"
    prerequisite=load_module("weighted_v4_prerequisite",p/"review/weighted_acceptance_gate.py").verify(p)
    assert prerequisite["module_count"]==6 and prerequisite["report_count"]==65 and prerequisite["all_recovery_gates_passed"]==23
    checks["mandatory_actual_weighted_v4_complete_65_report_gate_all_23_recovery_gates"]="PASS"
    checks["weighted_v4_exact_run_head_request_sources_and_complete_artifact_integrity"]="PASS"
    crossraw=p/"reference/accepted-cross-extension-helper-receipt.json"
    assert crossraw.stat().st_size==24624 and sha(crossraw)=="0857810388b084a3879ec94b2b61e658f60f88b6ade007af1abc717dd35c8b4d"
    cross=json.loads(crossraw.read_text());cr=json.loads((p/"reference/accepted-cross-extension-helper-request.json").read_text())
    assert cross["helper_check_passed"] is True and cross["kernel_compile_success"] is True and cross["axioms_allowed"] is True and cross["pinned_inputs_verified"] is True
    assert cross["evidence_commit"]=="52214d2cefa3302c0be5fc54730c542e04fd24a6" and cross["request_sha256"]==sha(p/"reference/accepted-cross-extension-helper-request.json")
    assert cross["module_count"]==6 and cross["theorem_count"]==cross["observed_axiom_report_count"]==63 and cross["diagnostic_audit_scope"]=="all_modules"
    assert cross["pins"]==r["pins"] and cross["missing_axiom_reports"]==cross["duplicate_axiom_reports"]==cross["audit_json_parse_error_lines"]==[]
    assert cross["diagnostic_failed_modules"]==cross["diagnostic_skipped_modules"]==[]
    expected_cross=r["modules"][:5]+[r["modules"][6]]
    assert cross["source_sha256"]=={m["name"]:m["sha256"] for m in expected_cross}
    crossnames=[n for m in expected_cross for n in m["declarations"]]
    assert set(cross["axioms"])==set(crossnames) and all(set(value)<=d.ALLOWED_AXIOMS for value in cross["axioms"].values())
    ledger=cross["compile_ledger"];assert ledger["all_modules_compiled"] is True and ledger["audit_scope"]=="all_modules"
    assert ledger["audit_module_names"]==[m["name"] for m in expected_cross] and ledger["audit_theorem_names"]==crossnames
    assert ledger["audit"]["kernel_compile_success"] is True and all(row["kernel_compile_success"] is True for row in ledger["modules"])
    integrity=json.loads((p/"reference/accepted-cross-extension-artifact-integrity.json").read_text())
    assert sha(p/"reference/accepted-cross-extension-artifact-integrity.json")=="974fd49f0feed63c8ffc0b172d3160e4cbce86d348ab33223beb8af8e9e2f952"
    assert integrity["integrity_passed"] is True and integrity["run_id"]==47280414298 and integrity["commit"]==cross["evidence_commit"]
    assert integrity["raw_receipt_sha256"]==sha(crossraw) and integrity["zip_bytes"]==1254192 and integrity["zip_sha256"]=="24f8eb9d7d336be1ba394ee4a54d3a70ce51889776625bd6812062dc4c0eeab8"
    weighted_raw=json.loads((p/"reference/accepted-weighted-v4-helper-receipt.json").read_text())
    accepted_names=set(cross["axioms"])|set(weighted_raw["axioms"])
    assert len(accepted_names)==74 and accepted_names=={n for m in r["modules"][:-1] for n in m["declarations"]}
    assert len(set(cross["axioms"])&set(weighted_raw["axioms"]))==54
    signedraw=p/"reference/actual-signed-v2-helper-receipt.json";assert sha(signedraw)=="dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8"
    signed=json.loads(signedraw.read_text());assert signed["helper_check_passed"] is True and signed["observed_axiom_report_count"]==54
    assert signed["source_sha256"]=={m["name"]:m["sha256"] for m in r["modules"][:5]}
    checks["actual_cross_extension_63_and_signed_54_receipts_exact_74_name_dependency_union"]="PASS"
    cfg=json.loads((p/"review/runtime-config-delta.json").read_text())
    desired={"MODULE_HASHES":{m["name"]:m["sha256"] for m in r["modules"]},"MODULE_IMPORTS":{m["name"]:m["imports"] for m in r["modules"]},"PACKET_KIND":"hosted_cross_fold","PACKET_REVISION":2,"THEOREM_COUNT":87,"NEW_THEOREM_COUNT":13,"DEPENDENCY_THEOREM_COUNT":74,"MODULE_SECONDS":dict(zip(NAMES,[480,480,480,120,300,300,180,180]))}
    assert cfg["top_level_assignments"]==desired
    original=(weighted/"run_hosted.py").read_text();expected=original
    for node in ast.parse(original).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in desired:
            name=node.targets[0].id;fragment=ast.get_source_segment(original,node)
            assert expected.count(fragment)==1;expected=expected.replace(fragment,name+" = "+json.dumps(desired[name],indent=4),1)
    replacements={"Expected the isolated weighted network v4 request":"Expected the isolated cross fold v2 request","Expected exactly 65 distinct helper theorems":"Expected exactly 87 distinct helper theorems"}
    assert cfg["replacements"]==replacements
    for left,right in replacements.items():assert expected.count(left)==1;expected=expected.replace(left,right,1)
    fragments=[]
    for node in ast.walk(ast.parse(expected)):
        if isinstance(node,ast.Dict):
            for key,value in zip(node.keys,node.values):
                if isinstance(key,ast.Constant) and key.value=="limitations":fragments.append(ast.get_source_segment(expected,value))
    assert len(fragments)==1;expected=expected.replace(fragments[0],json.dumps(cfg["receipt_limitations"],indent=4),1)
    assert (p/"run_hosted.py").read_text()==expected
    assert (p/"run_hosted.sh").read_bytes()==(weighted/"run_hosted.sh").read_bytes()==(old/"run_hosted.sh").read_bytes()
    assert d.COMPILE_SECONDS==1500 and d.AUDIT_SECONDS==180 and d.MODULE_SECONDS["WeightedNetwork35Review"]==300 and d.MODULE_SECONDS["CrossFold35Review"]==180
    assert d.RESERVE_BYTES==512*1024*1024
    checks["whole_runtime_reconstructed_from_accepted_weighted_v4_no_functional_changes"]="PASS"
    checks["same_strict_all_eight_87_gate_300_180_caps_1320_plus_180_and_shell_controls"]="PASS"
    remote="verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-cross-fold-v2"
    paths=[".github/workflows/c3333-cross-fold.yml"]+[remote+"/"+n for n in ["run_hosted.py","run_hosted.sh","helper-request.json"]]
    paths += [remote+"/"+m["source"] for m in r["modules"]]+[remote+"/reference/"+n for n in ["pinned-statement.lean","lake-manifest.json"]]
    expected=(weighted/"replay.yml").read_text().replace("hosted-lean-weighted-network-v4","hosted-lean-cross-fold-v2").replace(".github/workflows/c3333-weighted-network.yml",".github/workflows/c3333-cross-fold.yml").replace("name: C3333 weighted counter network","name: C3333 cross fold extension").replace("group: c3333-weighted-network-53e3f53c6189","group: c3333-cross-fold-53e3f53c6189")
    start=expected.index("    paths:\n");end=expected.index("\npermissions:",start)
    expected=expected[:start]+"    paths:\n"+"".join("      - "+x+"\n" for x in paths).rstrip("\n")+expected[end:]
    assert (p/"replay.yml").read_text()==expected
    workflow=yaml.load(expected,Loader=yaml.BaseLoader)
    assert workflow["on"]["push"]["paths"]==paths and len(paths)==14 and r["publication"]["remote_packet"]==remote
    assert workflow["on"]["push"]["branches"]==["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"]=={"group":"c3333-cross-fold-53e3f53c6189","cancel-in-progress":"false"} and workflow["permissions"]=={"contents":"read"}
    checks["new_owned_cross_fold_workflow_fourteen_exact_paths_independent_group_same_finalizer"]="PASS"
    assert snapshot_check(old,"SCAFFOLD-CHECKPOINT.json")["sha256"]=="6641603bc7cce9d8b20e573c71fefa4bf6791589c602e9db21873a06d0fd40e1"
    blocked=json.loads((old/"UNSEALED.json").read_text());assert blocked["gate"]["status"]=="FAILED_ACTUAL_RESULT" and blocked["gate"]["satisfied"] is False
    assert not (old/"MANIFEST.json").exists()
    assert snapshot_check(weighted)["sha256"]=="aea4ebe40fe1401b033219382f4d7adbb0e20669228c8e423aeb8ffa155c68b7"
    assert snapshot_check(source)["sha256"]=="a3b5777432910b9f3d72ff7488e1ccbfd3e074b637091dbbc58ce18ce2721439"
    checks["historical_blocked_v1_snapshot_and_frozen_dependency_source_packets_unchanged"]="PASS"
    prov=json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name;assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"];assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for f in p.rglob("*"):
        if f.is_file():assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["exact_provenance_and_protected_input_hashes"]="PASS"
    result={"status":"CROSS_FOLD_V2_STATIC_PASS_NEW_FOLD_UNCOMPILED","packet_kind":"hosted_cross_fold","packet_revision":2,"module_count":8,"theorem_count":87,"dependency_theorem_count":74,"new_theorem_count":13,"weighted_acceptance_gate":prerequisite,"request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),"workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":snapshot_check(p) if args.check_manifest else None,"lean_executed":False,"kernel_checked":False,"controls_rerun":False,"source_author_checker_rerun":False,"network_requests":0,"git_writes":0,"hosted_jobs_started":0,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
