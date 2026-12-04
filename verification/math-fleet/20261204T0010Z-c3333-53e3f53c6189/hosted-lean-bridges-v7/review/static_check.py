#!/usr/bin/env python3
"""Focused offline full V7 source/evidence update; no Lean, controls or network."""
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
OLD_SOURCE="3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45"
NEW_SOURCE="8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8"
OLD_MANIFEST="24b1bd7669ba27c86005037a8ee0520a49e9489f7d9efb7401acedbc2f4a97a9"
SOURCE_MANIFEST="52461165f3940f59ea19bdebb5f16881d51d1903f0bc42279b883c10b096ce9b"
FAILURE="bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871"
PARITY_RECEIPT="4449a68568b0113068d2d3ea78e735b597d8251045335ca3c99443644d9d2a76"


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def manifest_check(folder):
    value=json.loads((folder/"MANIFEST.json").read_text());names=set()
    for row in value["files"]:
        rel=Path(row["path"]);assert not rel.is_absolute() and ".." not in rel.parts and row["path"] not in names
        names.add(row["path"]);f=folder/rel
        assert f.is_file() and not f.is_symlink() and f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert {str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}==names|{"MANIFEST.json"}
    return {"sha256":sha(folder/"MANIFEST.json"),"bound_files":len(names),"bound_bytes":sum(row["bytes"] for row in value["files"])}


def theorem_headers(text):
    starts=list(re.finditer(r"^theorem\s+([A-Za-z0-9_]+)",text,re.M));result=[]
    for i,match in enumerate(starts):
        end=text.index(":= by",match.start())
        assert i+1==len(starts) or end<starts[i+1].start()
        result.append(text[match.start():end])
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--packet",type=Path,default=Path(__file__).resolve().parent.parent)
    ap.add_argument("--output",type=Path);ap.add_argument("--check-manifest",action="store_true")
    args=ap.parse_args();p=args.packet.resolve();w=p.parent;old=w/"hosted-lean-bridges-v6";source=w/"c3333-pattern-normalization-review-v5";checks={}
    for f in p.rglob("*.py"):ast.parse(f.read_text(),filename=str(f))
    for f in p.rglob("*.json"):json.loads(f.read_text())
    subprocess.run(["bash","-n",str(p/"run_hosted.sh")],check=True,timeout=15)
    checks["python_json_shell_syntax"]="PASS"
    spec=importlib.util.spec_from_file_location("full_v7_driver",p/"run_hosted.py");d=importlib.util.module_from_spec(spec);spec.loader.exec_module(d)
    r=d.request(p);before=json.loads((old/"helper-request.json").read_text())
    assert r["packet_kind"]=="hosted_lean_bridges" and r["packet_revision"]==7
    assert (d.THEOREM_COUNT,d.DEPENDENCY_THEOREM_COUNT,d.NEW_THEOREM_COUNT)==(191,53,138)
    assert [len(m["declarations"]) for m in r["modules"]]==[23,7,7,3,8,5,11,6,37,42,16,26]
    assert r["pins"]==before["pins"]==d.PINS and d.ALLOWED_AXIOMS=={"propext","Classical.choice","Quot.sound"}
    assert d.ORIGINAL_MODULES==["Geometry35","Sinz35","Encoding35"]
    assert r["new_modules_kernel_checked"] is False and r["hosted_job_started"] is False
    assert r["preserves_all_original_189_reports"] is True and r["all_191_report_names_retained"] is True
    assert r["new_public_helpers_added_this_revision"]==0 and r["additional_helper_declarations"]==before["additional_helper_declarations"]
    assert (r["previously_checked_exact_module_count"],r["previously_checked_exact_report_count"],r["reports_pending_corrected_sources"])==(11,165,26)
    for m,prior in zip(r["modules"],before["modules"],strict=True):
        for field in ["name","source","imports","local_imports","declarations"]:assert m[field]==prior[field]
        assert (p/m["source"]).read_bytes()==(w/m["local_review_source"]).read_bytes()
        if m["name"]!="PatternNormalization35Review":
            assert m["sha256"]==prior["sha256"] and m["bytes"]==prior["bytes"]
            assert (p/m["source"]).read_bytes()==(old/prior["source"]).read_bytes()
        if m["name"] in d.ORIGINAL_MODULES:
            for field in ["original_path","source_commit","source_repository"]:assert m[field]==prior[field]
    all_names=[n for m in r["modules"] for n in m["declarations"]]
    assert len(all_names)==len(set(all_names))==191
    audit=d.audit_source(r)
    assert audit==(p/"review/A214294IndependentHelperAudit.lean").read_text()==(old/"review/A214294IndependentHelperAudit.lean").read_text()
    assert re.findall(r"^#print axioms (\S+)$",audit,re.M)==all_names
    checks["same_twelve_modules_all_191_names_and_exact_full_audit"]="PASS"
    checks["eleven_retained_source_bytes_original_three_authentication_and_pins"]="PASS"
    name="derived/PatternNormalization35Review.lean";a=(old/name).read_text();b=(p/name).read_text()
    assert sha(old/name)==OLD_SOURCE and sha(p/name)==NEW_SOURCE and (p/name).stat().st_size==38818
    assert (p/name).read_bytes()==(source/"PatternNormalization35Review.lean").read_bytes()
    assert (p/"reference/PatternNormalization35Review.v4.lean").read_bytes()==(old/name).read_bytes()
    repair=json.loads((p/"reference/pattern-v5-repair-construction.json").read_text());assert len(repair["edits"])==2
    expected=a
    for edit in repair["edits"]:
        assert expected.count(edit["old"])==1;expected=expected.replace(edit["old"],edit["new"],1)
    assert expected==b
    assert "/-" not in repair["edits"][0]["old"]+repair["edits"][0]["new"] and "-/" not in repair["edits"][0]["old"]+repair["edits"][0]["new"]
    assert repair["edits"][1]["old"].startswith("theorem transposeRows_parity") and repair["edits"][1]["new"].startswith("theorem transposeRows_parity")
    assert theorem_headers(a)==theorem_headers(b) and len(theorem_headers(b))==26
    for pattern in [r"^#print axioms (.+)$",r"^#check (.+)$",r"^set_option (.+)$"]:assert re.findall(pattern,a,re.M)==re.findall(pattern,b,re.M)
    assert d.source_policy(p/name)["declared_theorems"]==json.loads((p/"reference/pattern-v5-theorem-inventory.json").read_text())["theorems"]==r["modules"][-1]["declarations"]
    assert sha(p/"reference/pattern-v5-SOURCE_REVIEW.json")=="c8d1208ed0e5cf58a602a50cdc94157437a132c3c6129cf468e1d4b6fcb4185c"
    checks["exact_frozen_v5_two_edit_reconstruction_same_26_headers_data_options_reports"]="PASS"
    raw=p/"reference/failed-v6-helper-receipt.json";assert sha(raw)==FAILURE and raw.stat().st_size==55623
    full=json.loads(raw.read_text());assert full["helper_check_passed"] is False and full["pinned_inputs_verified"] is True
    assert full["evidence_commit"]=="d560b54641fa42cf24e2a841edbb47b043f151b4" and full["request_sha256"]==sha(old/"helper-request.json")
    assert full["diagnostic_failed_modules"]==["PatternNormalization35Review"] and full["diagnostic_skipped_modules"]==[]
    assert full["diagnostic_audit_scope"]=="successful_modules_only" and full["observed_axiom_report_count"]==165
    assert full["compile_ledger"]["audit"]["kernel_compile_success"] is True
    rows={row["module"]:row for row in full["compile_ledger"]["modules"]}
    assert set(full["axioms"])=={n for m in r["modules"][:-1] for n in m["declarations"]}
    for m in r["modules"][:-1]:
        assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"]==m["sha256"]
        assert all(set(full["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    failed=rows["PatternNormalization35Review"]
    assert failed["source_sha256"]==OLD_SOURCE and failed["exit_code"]==-9 and failed["stopped_for"] is None
    assert failed["elapsed_seconds"]==890.105164296 and failed["compiler_errors"]==[]
    counter=lambda s:{line.split()[0]:int(line.split()[1]) for line in s.splitlines()}
    start,finish=counter(failed["cgroup_memory_events_before"]),counter(failed["cgroup_memory_events_after"])
    assert (start["max"],start["oom"],start["oom_kill"],finish["max"],finish["oom"],finish["oom_kill"])==(0,0,0,44,1,1)
    integrity=json.loads((p/"reference/failed-v6-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==FAILURE
    assert integrity["zip_bytes"]==2535269 and integrity["zip_sha256"]=="ab406771f9a1ecbd07df69dcb56072d8a594195225e11dc1c30a227afa8e2d03"
    checks["genuine_v6_false_result_with_exact_eleven_sources_and_165_allowed_reports"]="PASS"
    raw=p/"reference/actual-paired-parity-v1-helper-receipt.json"
    assert sha(raw)==PARITY_RECEIPT and raw.stat().st_size==23358
    paired=json.loads(raw.read_text());paired_request=json.loads((p/"reference/paired-parity-v1-helper-request.json").read_text())
    assert paired["evidence_commit"]=="c071ff6432afb9c87ad57b02fed38ec996c631ae"
    assert paired["request_sha256"]==sha(p/"reference/paired-parity-v1-helper-request.json")=="55cd4c6b68a540b5f169a7f74fad932d59afdafef77551909b96e18dd2d16cc8"
    assert paired["helper_check_passed"] is False and paired["kernel_compile_success"] is False and paired["pinned_inputs_verified"] is True
    assert paired["observed_axiom_report_count"]==64 and paired["diagnostic_audit_scope"]=="successful_modules_only"
    assert paired["diagnostic_failed_modules"]==["PatternPrefixIReview"] and paired["diagnostic_skipped_modules"]==[]
    rows={row["module"]:row for row in paired["compile_ledger"]["modules"]};i=rows["PatternPrefixIReview"];j=rows["PatternPrefixJReview"]
    assert i["source_sha256"]=="d9f32242a337c2bfdc36ffe5f409e7358fe3e8964aeb6567c6daf9a29e151518"
    assert i["exit_code"]==-9 and i["stopped_for"] is None and i["elapsed_seconds"]==116.50797241399997
    start,finish=counter(i["cgroup_memory_events_before"]),counter(i["cgroup_memory_events_after"])
    assert (start["max"],start["oom"],start["oom_kill"],finish["max"],finish["oom"],finish["oom_kill"])==(0,0,0,7235,66,1)
    assert j["source_sha256"]=="35fa5fd9b91e2b271cd78a5d6e1242f894609189530a5a8b28a14afabea798c8"
    assert j["kernel_compile_success"] is True and j["exit_code"]==0 and j["stopped_for"] is None
    assert j["elapsed_seconds"]==25.830270254000027 and j["compiler_errors"]==[]
    assert j["cgroup_memory_events_before"]==j["cgroup_memory_events_after"]==i["cgroup_memory_events_after"]
    for m in paired_request["modules"]:
        if m["name"]!="PatternPrefixIReview":
            assert rows[m["name"]]["kernel_compile_success"] is True and rows[m["name"]]["source_sha256"]==m["sha256"]
            assert all(n in paired["axioms"] and set(paired["axioms"][n])<=d.ALLOWED_AXIOMS for n in m["declarations"])
    assert set(paired["axioms"]).isdisjoint(r["modules"][-1]["declarations"])
    integrity=json.loads((p/"reference/actual-paired-parity-v1-artifact-integrity.json").read_text())
    assert integrity["integrity_passed"] is True and integrity["raw_receipt_sha256"]==PARITY_RECEIPT
    assert integrity["zip_bytes"]==1684942 and integrity["zip_sha256"]=="40ebfe3e5d0dc784da61b3b31e4b432b1056ff15dc22edcc9b97b64f3ca58f55"
    checks["actual_j_prefix_pass_i_oom_overall_false_and_unchanged_j_cumulative_counters"]="PASS"
    construction=json.loads((p/"reference/paired-source-prefix-construction.json").read_text())
    assert sha(p/"reference/paired-source-prefix-construction.json")=="ca8045bd053f5832f9053542a898af213babaf67b8f6a0a650954ebe1b839bf3"
    for row,text in zip(construction["prefixes"],[a,b],strict=True):
        prefix=text.encode()[:row["cut_end_byte_exclusive"]]
        assert hashlib.sha256(text.encode()).hexdigest()==row["full_source_sha256"]
        assert hashlib.sha256(prefix).hexdigest()==row["original_prefix_sha256"] and prefix.endswith(b"#check transposeRows_parity\n")
        rename=row["namespace_rename"];assert prefix.decode().count(rename["from"])==1
        expected=construction["common_preamble_utf8"]+prefix.decode().replace(rename["from"],rename["to"],1)+row["appended_suffix_utf8"]
        f=p/"reference"/row["source"]
        assert f.read_text()==expected and sha(f)==row["source_sha256"]==rows[row["module"]]["source_sha256"]
        assert row["axiom_report_count"]==row["progress_marker_count"]==4
    assert r["latest_paired_parity_diagnostic"]["diagnostic_reports_added_to_full_inventory"]==0
    assert r["modules"][-1]["full_module_kernel_checked"] is False
    checks["accepted_candidate_prefix_exactly_reconstructed_from_full_v5_no_full_module_credit"]="PASS"
    delta={OLD_SOURCE:NEW_SOURCE,"PACKET_REVISION = 6":"PACKET_REVISION = 7","Expected the isolated hosted bridge v6 request":"Expected the isolated hosted bridge v7 request"}
    assert json.loads((p/"review/update-map.json").read_text())["driver_exact_replacements"]==delta
    expected=(old/"run_hosted.py").read_text()
    for left,right in delta.items():assert expected.count(left)==1;expected=expected.replace(left,right,1)
    assert (p/"run_hosted.py").read_text()==expected and (p/"run_hosted.sh").read_bytes()==(old/"run_hosted.sh").read_bytes()
    assert d.COMPILE_SECONDS==1500 and d.AUDIT_SECONDS==180 and d.MODULE_SECONDS["PatternNormalization35Review"]==900
    assert d.RESERVE_BYTES==512*1024*1024
    checks["whole_driver_only_three_metadata_substitutions_same_12_191_gate_and_resources"]="PASS"
    expected=(old/"replay.yml").read_text().replace("hosted-lean-bridges-v6","hosted-lean-bridges-v7")
    assert (p/"replay.yml").read_text()==expected;workflow=yaml.load(expected,Loader=yaml.BaseLoader)
    remote="verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-bridges-v7"
    paths=[".github/workflows/c3333-independent-bridges.yml"]+[remote+"/"+n for n in ["run_hosted.py","run_hosted.sh","helper-request.json"]]
    paths += [remote+"/"+m["source"] for m in r["modules"]]+[remote+"/reference/"+n for n in ["pinned-statement.lean","lake-manifest.json"]]
    assert workflow["on"]["push"]["paths"]==paths and len(paths)==18 and r["publication"]["remote_packet"]==remote
    assert workflow["on"]["push"]["branches"]==["verification/math-fleet/20261204-c3333-53e3f53c6189"]
    before_workflow=yaml.load((old/"replay.yml").read_text(),Loader=yaml.BaseLoader)
    assert workflow["concurrency"]==before_workflow["concurrency"] and workflow["permissions"]=={"contents":"read"}
    checks["workflow_prefix_only_eighteen_exact_paths_same_group_and_finalizer"]="PASS"
    prov=json.loads((p/"source-provenance.json").read_text())
    for name,row in prov["packet_inputs"].items():
        f=p/name;assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    for row in prov["protected_workspace_files"]:
        f=w/row["path"];assert f.stat().st_size==row["bytes"] and sha(f)==row["sha256"]
    assert manifest_check(old)["sha256"]==OLD_MANIFEST and manifest_check(source)["sha256"]==SOURCE_MANIFEST
    assert sha(p/"reference/pattern-v5-MANIFEST.json")==SOURCE_MANIFEST
    assert manifest_check(w/"c3333-pattern-prefix-diagnostic-v4")["sha256"]=="3e3e509b32b9badda0b567987b00076441c703390e05fd3ef2ffe02eef50d7ea"
    for f in p.rglob("*"):
        if f.is_file():assert re.search(rb"Automation_[0-9a-f]{32}",f.read_bytes()) is None
    checks["frozen_source_review_provenance_and_protected_manifests"]="PASS"
    result={"status":"BRIDGES_V7_FOCUSED_STATIC_PASS_FULL_PATTERN_UNCOMPILED","packet_revision":7,"module_count":12,"theorem_count":191,"dependency_theorem_count":53,"new_theorem_count":138,"previously_checked_exact_module_count":11,"previously_checked_exact_report_count":165,"reports_pending_full_pattern":26,"diagnostic_report_credit":0,"request_sha256":sha(p/"helper-request.json"),"driver_sha256":sha(p/"run_hosted.py"),"workflow_sha256":sha(p/"replay.yml"),"checks":checks,"manifest_checked":manifest_check(p) if args.check_manifest else None,"lean_executed":False,"kernel_checked":False,"controls_rerun":False,"source_author_checker_rerun":False,"network_requests":0,"git_writes":0,"hosted_jobs_started":0,"official_checked":False,"full_root_accepted":False,"publication_ready":False}
    if args.output:args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":main()
