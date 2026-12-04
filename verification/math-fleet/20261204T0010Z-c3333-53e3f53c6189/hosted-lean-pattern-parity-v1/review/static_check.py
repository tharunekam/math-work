#!/usr/bin/env python3
"""Offline paired parity comparison check; no Lean, network or controls."""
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
NAMES=["Geometry35","PhysicalSymmetry35Review","PatternPrefixIReview","PatternPrefixJReview"]
PREFIX_HASHES=["d9f32242a337c2bfdc36ffe5f409e7358fe3e8964aeb6567c6daf9a29e151518","35fa5fd9b91e2b271cd78a5d6e1242f894609189530a5a8b28a14afabea798c8"]
PREFIX_COUNTS=[4,4]
FAILURE="bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871"
REMOTE="verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-parity-v1"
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
    old=w/"hosted-lean-pattern-prefix-v3";full_old=w/"hosted-lean-bridges-v6";source=w/"c3333-pattern-prefix-diagnostic-v4";checks={}
    for f in p.rglob("*.py"):ast.parse(f.read_text(),filename=str(f))
    for f in p.rglob("*.json"):json.loads(f.read_text())
    subprocess.run(["bash","-n",str(p/"run_hosted.sh")],check=True,timeout=15)
    checks["python_json_shell_syntax"]="PASS"
    spec=importlib.util.spec_from_file_location("prefix_diagnostic_driver",p/"run_hosted.py")
    d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d);r=d.request(p)
    assert d.MODULES==NAMES and d.ORIGINAL_MODULES==["Geometry35"]
    assert (d.THEOREM_COUNT,d.DEPENDENCY_THEOREM_COUNT,d.NEW_THEOREM_COUNT)==(68,60,8)
    assert [len(m["declarations"]) for m in r["modules"]]==[23,37,4,4]
    assert r["packet_kind"]=="hosted_pattern_parity_comparison" and r["packet_revision"]==1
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
    checks["exact_four_module_68_report_closure_original_geometry_only"]="PASS"
    checks["two_successful_dependency_sources_and_pins_unchanged"]="PASS"
    construction=json.loads((p/"reference/prefix-construction.json").read_text())
    assert sha(p/"reference/prefix-construction.json")=="ca8045bd053f5832f9053542a898af213babaf67b8f6a0a650954ebe1b839bf3"==r["prefix_construction_sha256"]
    assert construction["kind"]=="exact_parity_certificate_prefix_comparison"
    expected_full={"baseline_v4":(36435,"3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45"),
                   "candidate_v5":(38818,"8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8")}
    full_sources={}
    for key,(size,digest) in expected_full.items():
        row=construction["full_sources"][key];f=p/row["path"]
        assert f.stat().st_size==row["bytes"]==size and sha(f)==row["sha256"]==digest
        full_sources[key]=f.read_bytes()
    assert set(construction["full_sources"])==set(expected_full)
    assert construction["common_preamble_utf8"].startswith("/-\n")
    assert hashlib.sha256(construction["common_preamble_utf8"].encode()).hexdigest()==construction["common_preamble_sha256"]
    assert [x["cut_end_byte_exclusive"] for x in construction["prefixes"]]==[20484,22867]
    assert [x["cut_through_line"] for x in construction["prefixes"]]==[776,821]
    short=["catalogRows_size","transposeRows_size","catalogIndex_bounded","transposeRows_parity"]
    retained=[]
    for i,(row,module) in enumerate(zip(construction["prefixes"],r["modules"][2:],strict=True)):
        key=["baseline_v4","candidate_v5"][i]
        assert row["role"]==row["full_source_key"]==module["comparison_role"]==key
        full=full_sources[key];prefix=full[:row["cut_end_byte_exclusive"]]
        assert hashlib.sha256(prefix).hexdigest()==row["original_prefix_sha256"]
        assert row["full_source_sha256"]==module["full_source_sha256"]==hashlib.sha256(full).hexdigest()
        assert prefix.count(b"\n")==row["cut_through_line"] and prefix.endswith(b"#check transposeRows_parity\n")
        text=prefix.decode();rename=row["namespace_rename"]
        assert rename["from"]=="namespace Packing35.PatternNormalizationReview\n" and text.count(rename["from"])==rename["occurrences"]==1
        assert rename["to"]=="namespace Packing35."+module["name"]+"\n"
        suffix="\n"+"".join("#print axioms "+name+"\n" for name in short)+"\nend "+row["namespace"]+"\n"
        assert row["appended_suffix_utf8"]==suffix
        assert hashlib.sha256(suffix.encode()).hexdigest()==row["appended_suffix_sha256"]
        expected=construction["common_preamble_utf8"]+text.replace(rename["from"],rename["to"],1)+suffix
        f=p/module["source"]
        assert f.read_text()==expected and sha(f)==PREFIX_HASHES[i]==row["source_sha256"]
        assert f.stat().st_size==row["source_bytes"]==[20970,23353][i]
        assert module["declarations"]==row["theorems"]==[row["namespace"]+"."+name for name in short]
        assert row["namespace"]=="Packing35."+module["name"]
        assert re.findall(r"^namespace (.+)$",d.lean_code(expected),re.M)==[row["namespace"]]
        assert re.findall(r"^end (.+)$",d.lean_code(expected),re.M)==[row["namespace"]]
        assert re.findall(r"^#print axioms (.+)$",d.lean_code(expected),re.M)==short
        assert row["progress_marker_count"]==row["axiom_report_count"]==4
        assert re.findall(r"^#check (.+)$",d.lean_code(expected),re.M)==short
        assert module["prefix_cut_end_byte_exclusive"]==row["cut_end_byte_exclusive"]
        assert module["prefix_cut_through_line"]==row["cut_through_line"]
        assert "Packing35.PatternNormalizationReview." not in text
        retained.append(text)
    first="theorem catalogRows_size";parity="theorem transposeRows_parity"
    assert retained[0][retained[0].index(first):retained[0].index(parity)]==retained[1][retained[1].index(first):retained[1].index(parity)]
    assert retained[0][retained[0].index(parity):].split(":= by",1)[0]==retained[1][retained[1].index(parity):].split(":= by",1)[0]
    repair=json.loads((p/"reference/full-v5-repair-construction.json").read_text())
    assert len(repair["edits"])==2
    rebuilt=full_sources["baseline_v4"].decode()
    for edit in repair["edits"]:
        assert rebuilt.count(edit["old"])==1;rebuilt=rebuilt.replace(edit["old"],edit["new"],1)
    assert rebuilt==full_sources["candidate_v5"].decode()
    assert repair["edits"][1]["old"].startswith(parity) and repair["edits"][1]["new"].startswith(parity)
    assert repair["edits"][1]["old"].split(":= by",1)[0]==repair["edits"][1]["new"].split(":= by",1)[0]
    assert "/-" not in repair["edits"][0]["old"]+repair["edits"][0]["new"] and "-/" not in repair["edits"][0]["old"]+repair["edits"][0]["new"]
    inventory=json.loads((p/"reference/full-v5-theorem-inventory.json").read_text())["theorems"]
    assert len(inventory)==26
    assert d.source_policy(p/"reference/PatternNormalization35Review.v4.lean")["declared_theorems"]==inventory
    assert d.source_policy(p/"reference/PatternNormalization35Review.v5.lean")["declared_theorems"]==inventory
    assert sha(p/"reference/full-v5-SOURCE_REVIEW.json")=="c8d1208ed0e5cf58a602a50cdc94157437a132c3c6129cf468e1d4b6fcb4185c"
    assert sha(p/"reference/prefix-source-SOURCE_REVIEW.json")=="9c6a27b66ba668c0e4ca680f3e6873c95bb0af062552ad8f5b1947f11fd180fc"
    assert r["comparison"]["new_mathematical_credit"]==0 and r["comparison"]["full_candidate_execution_requested"] is False
    assert r["comparison"]["baseline_full_source_sha256"]==expected_full["baseline_v4"][1]
    assert r["comparison"]["candidate_full_source_sha256"]==expected_full["candidate_v5"][1]
    assert r["full_pattern_reports_still_required"]==26 and r["full_bridge_reports_still_required"]==191
    checks["exact_candidate_two_edit_reconstruction_same_26_statements_data_options_and_independent_reviews"]="PASS"
    checks["same_four_statement_comparison_and_no_full_pattern_credit"]="PASS"
    all_names=[n for m in r["modules"] for n in m["declarations"]]
    assert len(all_names)==len(set(all_names))==68
    audit=d.audit_source(r);assert audit==(p/"review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^import (\S+)$",audit,re.M)==NAMES
    assert re.findall(r"^#print axioms (\S+)$",audit,re.M)==all_names
    checks["exact_prefix_byte_reconstruction_distinct_namespaces_and_eight_diagnostic_reports"]="PASS"
    checks["exact_68_name_full_diagnostic_audit"]="PASS"
    prior_raw=p/"reference/failed-prefix-v3-helper-receipt.json"
    prior_sha="58e1ef6e840229680a3170dff9d51d8061a9ed06d789fbdc278c01ad685bd179"
    assert sha(prior_raw)==prior_sha and prior_raw.stat().st_size==26039
    prior=json.loads(prior_raw.read_text())
    assert prior["helper_check_passed"] is False and prior["pinned_inputs_verified"] is True
    assert prior["evidence_commit"]=="8132bd7ed766ce841a54641734cee3fedd6c4d4d"
    assert prior["request_sha256"]==sha(old/"helper-request.json")
    assert prior["observed_axiom_report_count"]==60 and prior["diagnostic_audit_scope"]=="successful_modules_only"
    assert prior["diagnostic_failed_modules"]==["PatternPrefixFReview","PatternPrefixGReview","PatternPrefixHReview"]
    assert prior["diagnostic_skipped_modules"]==[]
    prior_rows={row["module"]:row for row in prior["compile_ledger"]["modules"]}
    for name in ["PatternPrefixFReview","PatternPrefixGReview","PatternPrefixHReview"]:
        row=prior_rows[name]
        assert row["exit_code"]==-15 and row["stopped_for"]=="module_timeout" and row["timeout_seconds"]==180
        assert row["compiler_errors"]==[] and row["stdout_sha256"]==row["stderr_sha256"]==hashlib.sha256(b"").hexdigest()
        for field in ["cgroup_memory_events_before","cgroup_memory_events_after"]:
            assert all(int(line.split()[1])==0 for line in row[field].splitlines())
    for module in r["modules"][:2]:
        row=prior_rows[module["name"]]
        assert row["kernel_compile_success"] is True and row["source_sha256"]==module["sha256"]
        assert all(name in prior["axioms"] and set(prior["axioms"][name])<=d.ALLOWED_AXIOMS for name in module["declarations"])
    prior_integrity=json.loads((p/"reference/failed-prefix-v3-artifact-integrity.json").read_text())
    assert prior_integrity["integrity_passed"] is True and prior_integrity["raw_receipt_sha256"]==prior_sha
    assert prior_integrity["zip_bytes"]==703862 and prior_integrity["zip_sha256"]=="f9002a65df2a5452ecd99908bad906765963e67aa4f08e2eae891c76700da020"
    assert before["diagnostic_only"] is True and before["full_pattern_module_checked"] is False
    checks["actual_previous_prefix_v3_three_module_timeouts_zero_oom_and_60_reports"]="PASS"
    checks["timeout_evidence_kept_distinct_from_full_v6_oom"]="PASS"
    raw=p/"reference/failed-v6-helper-receipt.json";assert sha(raw)==FAILURE and raw.stat().st_size==55623
    failure=json.loads(raw.read_text());assert failure["helper_check_passed"] is False and failure["pinned_inputs_verified"] is True
    assert failure["evidence_commit"]=="d560b54641fa42cf24e2a841edbb47b043f151b4" and failure["request_sha256"]==sha(full_old/"helper-request.json")
    assert failure["diagnostic_audit_scope"]=="successful_modules_only" and failure["observed_axiom_report_count"]==165
    assert failure["diagnostic_failed_modules"]==["PatternNormalization35Review"] and failure["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows={row["module"]:row for row in failure["compile_ledger"]["modules"]}
    for m in r["modules"][:2]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"]==m["sha256"]
        assert all(n in failure["axioms"] and set(failure["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    failed=rows["PatternNormalization35Review"]
    assert failed["exit_code"]==-9 and failed["stopped_for"] is None and failed["compiler_errors"]==[]
    assert failed["elapsed_seconds"]==890.105164296
    counters=lambda s:{line.split()[0]:int(line.split()[1]) for line in s.splitlines()}
    a,b=counters(failed["cgroup_memory_events_before"]),counters(failed["cgroup_memory_events_after"])
    assert (a["max"],a["oom"],a["oom_kill"],b["max"],b["oom"],b["oom_kill"])==(0,0,0,44,1,1)
    integrity=json.loads((p/"reference/failed-v6-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==FAILURE
    assert integrity["zip_bytes"]==2535269 and integrity["zip_sha256"]=="ab406771f9a1ecbd07df69dcb56072d8a594195225e11dc1c30a227afa8e2d03"
    checks["genuine_v6_failure_oom_and_60_selected_allowed_reports"]="PASS"
    checks["actual_artifact_integrity_reference"]="PASS"
    cfg=json.loads((p/"review/runtime-config-delta.json").read_text())
    desired={"MODULE_HASHES":{m["name"]:m["sha256"] for m in r["modules"]},"MODULE_IMPORTS":{m["name"]:m["imports"] for m in r["modules"]},
             "ORIGINAL_MODULES":["Geometry35"],"PACKET_KIND":"hosted_pattern_parity_comparison","PACKET_REVISION":1,"THEOREM_COUNT":68,
             "NEW_THEOREM_COUNT":8,"DEPENDENCY_THEOREM_COUNT":60,"MODULE_SECONDS":dict(zip(NAMES,[480,300,180,180]))}
    assert cfg["top_level_assignments"]==desired
    original=(old/"run_hosted.py").read_text();expected=original
    for node in ast.parse(original).body:
        if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name) and node.targets[0].id in desired:
            name=node.targets[0].id;fragment=ast.get_source_segment(original,node)
            assert expected.count(fragment)==1;expected=expected.replace(fragment,name+" = "+json.dumps(desired[name],indent=4),1)
    replacements={"Expected the isolated Pattern prefix diagnostic v3 request":"Expected the isolated Pattern parity comparison v1 request","Expected exactly 98 distinct helper theorems":"Expected exactly 68 distinct helper theorems"}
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
    expected=(old/"replay.yml").read_text().replace("hosted-lean-pattern-prefix-v3","hosted-lean-pattern-parity-v1")
    expected=expected.replace("Read the original three dependencies at the frozen source commit","Read the original Geometry dependency at the frozen source commit")
    a=expected.index("    paths:\n");b=expected.index("\npermissions:",a)
    expected=expected[:a]+"    paths:\n"+"".join("      - "+x+"\n" for x in paths).rstrip("\n")+expected[b:]
    assert (p/"replay.yml").read_text()==expected
    workflow=yaml.load(expected,Loader=yaml.BaseLoader)
    assert workflow["on"]["push"]["paths"]==paths and len(paths)==10 and r["publication"]["remote_packet"]==REMOTE
    assert workflow["on"]["push"]["branches"]==["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    assert workflow["concurrency"]=={"group":"c3333-pattern-prefix-53e3f53c6189","cancel-in-progress":"false"}
    assert workflow["permissions"]=={"contents":"read"}
    checks["diagnostic_workflow_group_ten_paths_same_finalizer_and_permissions"]="PASS"
    prov=json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name;assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"];assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert manifest_check(old)["sha256"]=="39a1d1f7fcf7149300ccb2a570e770ddd0e6576e255dde13648ad732ccd0f5a1"
    assert manifest_check(source)["sha256"]==prov["prefix_source_manifest_sha256"]=="3e3e509b32b9badda0b567987b00076441c703390e05fd3ef2ffe02eef50d7ea"
    assert manifest_check(w/"c3333-pattern-normalization-review-v5")["sha256"]==prov["candidate_source_manifest_sha256"]=="52461165f3940f59ea19bdebb5f16881d51d1903f0bc42279b883c10b096ce9b"
    assert sha(p/"reference/full-v5-MANIFEST.json")==prov["candidate_source_manifest_sha256"]
    assert (p/"reference/prefix-source-MANIFEST.json").read_bytes()==(source/"MANIFEST.json").read_bytes()
    for f in p.rglob("*"):
        if f.is_file():assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["frozen_source_packet_provenance_and_protected_manifests"]="PASS"
    result={"status":"PATTERN_PARITY_COMPARISON_STATIC_PASS_UNCOMPILED","packet_kind":"hosted_pattern_parity_comparison","packet_revision":1,"diagnostic_only":True,"module_count":4,"theorem_count":68,
            "dependency_theorem_count":60,"new_theorem_count":8,"full_pattern_module_checked":False,"request_sha256":sha(p/"helper-request.json"),
            "driver_sha256":sha(p/"run_hosted.py"),"workflow_sha256":sha(p/"replay.yml"),"checks":checks,
            "manifest_checked":manifest_check(p) if args.check_manifest else None,"lean_executed":False,"kernel_checked":False,"controls_rerun":False,
            "network_requests":0,"git_writes":0,"hosted_jobs_started":0,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
