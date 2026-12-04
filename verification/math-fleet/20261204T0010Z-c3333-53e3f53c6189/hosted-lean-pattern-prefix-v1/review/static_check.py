#!/usr/bin/env python3
"""Offline exact-prefix diagnostic preparation check; no Lean, network or controls."""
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
NAMES=["Geometry35","PhysicalSymmetry35Review","PatternPrefixAReview","PatternPrefixBReview"]
PREFIX_HASHES=["8e19212bfd2266f96fc72b95f19f0864d568ee2766cacb7982bd8db94d9dd330","ab635b4ba72d5be3625fed231ba8b90e21dfc867a780775b5227b777ef44ad1b"]
FAILURE="dfcd690e208999dbfab1e7a9196c4234c84fc09235362f90d444e978c27fe984"
REMOTE="verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-prefix-v1"
WORKFLOW=".github/workflows/c3333-pattern-prefix.yml"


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
    old=w/"hosted-lean-bridges-v5";source=w/"c3333-pattern-prefix-diagnostic-v1";checks={}
    for f in p.rglob("*.py"):ast.parse(f.read_text(),filename=str(f))
    for f in p.rglob("*.json"):json.loads(f.read_text())
    subprocess.run(["bash","-n",str(p/"run_hosted.sh")],check=True,timeout=15)
    checks["python_json_shell_syntax"]="PASS"
    spec=importlib.util.spec_from_file_location("prefix_diagnostic_driver",p/"run_hosted.py")
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d);r=d.request(p)
    assert d.MODULES==NAMES and d.ORIGINAL_MODULES==["Geometry35"]
    assert (d.THEOREM_COUNT,d.DEPENDENCY_THEOREM_COUNT,d.NEW_THEOREM_COUNT)==(65,60,5)
    assert [len(m["declarations"]) for m in r["modules"]]==[23,37,2,3]
    assert r["packet_kind"]=="hosted_pattern_prefix_diagnostics" and r["packet_revision"]==1
    assert r["diagnostic_only"] is True and r["full_pattern_module_checked"] is False
    assert r["new_modules_kernel_checked"] is False and r["hosted_job_started"] is False
    assert d.ALLOWED_AXIOMS=={"propext","Classical.choice","Quot.sound"}
    before=json.loads((old/"helper-request.json").read_text());prior_modules={m["name"]:m for m in before["modules"]}
    assert r["pins"]==before["pins"]==d.PINS
    for m in r["modules"]:
        assert (p/m["source"]).read_bytes()==(w/m["local_review_source"]).read_bytes()
    for m in r["modules"][:2]:
        prior=prior_modules[m["name"]]
        for key in ["name","sha256","bytes","declarations","imports","local_imports"]:assert m[key]==prior[key]
        assert (p/m["source"]).read_bytes()==(old/prior["source"]).read_bytes()
    assert r["modules"][0]["original_path"]==prior_modules["Geometry35"]["original_path"]
    assert all("original_path" not in m for m in r["modules"][1:])
    checks["exact_four_module_65_report_closure_original_geometry_only"]="PASS"
    checks["two_successful_dependency_sources_and_pins_unchanged"]="PASS"
    construction=json.loads((p/"reference/prefix-construction.json").read_text())
    full=(p/"reference/failed-v5-PatternNormalization35Review.lean").read_bytes()
    assert len(full)==34580 and hashlib.sha256(full).hexdigest()=="43edc5cc8dc98d69f7679093d7dd313c4c139394ba50c4eaec7626700a397162"
    assert construction["full_source_sha256"]==hashlib.sha256(full).hexdigest()
    assert [x["cut_end_byte_exclusive"] for x in construction["prefixes"]]==[19823,19948]
    for i,(row,module) in enumerate(zip(construction["prefixes"],r["modules"][2:],strict=True)):
        prefix=full[:row["cut_end_byte_exclusive"]]
        assert hashlib.sha256(prefix).hexdigest()==row["original_prefix_sha256"]
        text=prefix.decode();rename=row["namespace_rename"]
        assert rename["from"]=="namespace Packing35.PatternNormalizationReview\n" and text.count(rename["from"])==1
        assert rename["to"]=="namespace Packing35."+module["name"]+"\n"
        expected=construction["common_preamble_utf8"]+text.replace(rename["from"],rename["to"],1)+row["appended_suffix_utf8"]
        f=p/module["source"]
        assert f.read_text()==expected and sha(f)==PREFIX_HASHES[i]==row["source_sha256"]
        assert module["declarations"]==row["theorems"] and len(module["declarations"])==i+2
        assert row["namespace"]=="Packing35."+module["name"]
        assert len(re.findall(r"^#print axioms ",d.lean_code(expected),re.M))==i+2
        assert row["last_included_marker"] in prefix.decode().splitlines()[-1]
    all_names=[n for m in r["modules"] for n in m["declarations"]]
    assert len(all_names)==len(set(all_names))==65
    audit=d.audit_source(r);assert audit==(p/"review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^import (\S+)$",audit,re.M)==NAMES
    assert re.findall(r"^#print axioms (\S+)$",audit,re.M)==all_names
    checks["exact_prefix_byte_reconstruction_distinct_namespaces_and_five_reports"]="PASS"
    checks["exact_65_name_full_diagnostic_audit"]="PASS"
    raw=p/"reference/failed-v5-helper-receipt.json";assert sha(raw)==FAILURE and raw.stat().st_size==55497
    failure=json.loads(raw.read_text());assert failure["helper_check_passed"] is False and failure["pinned_inputs_verified"] is True
    assert failure["evidence_commit"]=="330124f883bbf0a30a9616edc2c3f0b7f5d65b26" and failure["request_sha256"]==sha(old/"helper-request.json")
    assert failure["diagnostic_audit_scope"]=="successful_modules_only" and failure["observed_axiom_report_count"]==165
    assert failure["diagnostic_failed_modules"]==["PatternNormalization35Review"] and failure["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows={row["module"]:row for row in failure["compile_ledger"]["modules"]}
    for m in r["modules"][:2]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"]==m["sha256"]
        assert all(n in failure["axioms"] and set(failure["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    failed=rows["PatternNormalization35Review"]
    assert failed["exit_code"]==-9 and failed["stopped_for"] is None and failed["compiler_errors"]==[]
    assert failed["elapsed_seconds"]==53.25077604499995
    counters=lambda s:{line.split()[0]:int(line.split()[1]) for line in s.splitlines()}
    a,b=counters(failed["cgroup_memory_events_before"]),counters(failed["cgroup_memory_events_after"])
    assert (a["max"],a["oom"],a["oom_kill"],b["max"],b["oom"],b["oom_kill"])==(0,0,0,58,1,1)
    integrity=json.loads((p/"reference/failed-v5-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==FAILURE
    assert integrity["zip_bytes"]==2533232 and integrity["zip_sha256"]=="4c62b20d88fc9169b19d52ce8b1d72724da9091ea9db61a4204080c1ebab228d"
    checks["genuine_v5_failure_oom_and_60_selected_allowed_reports"]="PASS"
    checks["actual_artifact_integrity_reference"]="PASS"
    cfg=json.loads((p/"review/runtime-config-delta.json").read_text())
    desired={"MODULE_HASHES":{m["name"]:m["sha256"] for m in r["modules"]},"MODULE_IMPORTS":{m["name"]:m["imports"] for m in r["modules"]},
             "ORIGINAL_MODULES":["Geometry35"],"PACKET_KIND":"hosted_pattern_prefix_diagnostics","PACKET_REVISION":1,"THEOREM_COUNT":65,
             "NEW_THEOREM_COUNT":5,"DEPENDENCY_THEOREM_COUNT":60,"MODULE_SECONDS":dict(zip(NAMES,[480,300,180,180]))}
    assert cfg["top_level_assignments"]==desired
    original=(old/"run_hosted.py").read_text();expected=original
    for node in ast.parse(original).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in desired:
            name=node.targets[0].id;fragment=ast.get_source_segment(original,node)
            assert expected.count(fragment)==1;expected=expected.replace(fragment,name+" = "+json.dumps(desired[name],indent=4),1)
    replacements={"Expected the isolated hosted bridge v5 request":"Expected the isolated Pattern prefix diagnostic v1 request","Expected exactly 189 distinct helper theorems":"Expected exactly 65 distinct helper theorems"}
    assert cfg["replacements"]==replacements
    for a,b in replacements.items():assert expected.count(a)==1;expected=expected.replace(a,b)
    for node in ast.walk(ast.parse(expected)):
        if isinstance(node,ast.Dict):
            for key,value in zip(node.keys,node.values):
                if isinstance(key,ast.Constant) and key.value=="limitations":
                    fragment=ast.get_source_segment(expected,value);expected=expected.replace(fragment,json.dumps(cfg["receipt_limitations"],indent=4),1)
    assert (p/"run_hosted.py").read_text()==expected
    assert (p/"run_hosted.sh").read_bytes()==(old/"run_hosted.sh").read_bytes()
    assert d.COMPILE_SECONDS==1500 and d.AUDIT_SECONDS==180 and d.RESERVE_BYTES==512*1024*1024
    checks["whole_runtime_delta_inventory_identity_scope_only_same_strict_gates"]="PASS"
    checks["prefix_caps_180_same_1320_source_180_audit_and_cgroup_controls"]="PASS"
    paths=[WORKFLOW]+[REMOTE+"/"+n for n in ["run_hosted.py","run_hosted.sh","helper-request.json"]]
    paths += [REMOTE+"/"+m["source"] for m in r["modules"]]+[REMOTE+"/reference/"+n for n in ["pinned-statement.lean","lake-manifest.json"]]
    expected=(old/"replay.yml").read_text().replace("hosted-lean-bridges-v5","hosted-lean-pattern-prefix-v1").replace("C3333 independent Lean bridges","C3333 Pattern prefix diagnostics").replace("c3333-independent-bridges","c3333-pattern-prefix")
    a=expected.index("    paths:\n");b=expected.index("\npermissions:",a)
    expected=expected[:a]+"    paths:\n"+"".join("      - "+x+"\n" for x in paths).rstrip("\n")+expected[b:]
    assert (p/"replay.yml").read_text()==expected
    workflow=yaml.load(expected,Loader=yaml.BaseLoader)
    assert workflow["on"]["push"]["paths"]==paths and len(paths)==10 and r["publication"]["remote_packet"]==REMOTE
    assert workflow["on"]["push"]["branches"]==["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"]=={"group":"c3333-pattern-prefix-53e3f53c6189","cancel-in-progress":"false"}
    assert workflow["permissions"]=={"contents":"read"}
    checks["dedicated_workflow_group_ten_paths_same_finalizer_and_permissions"]="PASS"
    prov=json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name;assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"];assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert manifest_check(old)["sha256"]=="70edc815d0819e28b97fc52a8186b02578460551c3d66f3c43e807b6a4288e63"
    assert manifest_check(source)["sha256"]==prov["prefix_source_manifest_sha256"]=="5f4a6514c6e11bb89141c2d3b8534acbb7a2fd5af2a43b5de2e3371962d5f24c"
    for f in p.rglob("*"):
        if f.is_file():assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["frozen_source_packet_provenance_and_protected_manifests"]="PASS"
    result={"status":"PATTERN_PREFIX_DIAGNOSTIC_STATIC_PASS_UNCOMPILED","packet_revision":1,"diagnostic_only":True,"module_count":4,"theorem_count":65,
            "dependency_theorem_count":60,"new_theorem_count":5,"full_pattern_module_checked":False,"request_sha256":sha(p/"helper-request.json"),
            "driver_sha256":sha(p/"run_hosted.py"),"workflow_sha256":sha(p/"replay.yml"),"checks":checks,
            "manifest_checked":manifest_check(p) if args.check_manifest else None,"lean_executed":False,"kernel_checked":False,"controls_rerun":False,
            "network_requests":0,"git_writes":0,"hosted_jobs_started":0,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
