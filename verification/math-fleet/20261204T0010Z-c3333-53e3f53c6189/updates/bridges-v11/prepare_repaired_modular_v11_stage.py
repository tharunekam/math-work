#!/usr/bin/env python3
"""Plan a repaired 18-module full bridge; stage only after actual 4/69 acceptance."""
import argparse
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
BASE = ROOT/"hosted-lean-bridges-v8"
POST = ROOT/"hosted-lean-pattern-post12-v1"
PAIR_V1 = ROOT/"hosted-lean-pattern-transpose-pair-v1"
PAIR = ROOT/"hosted-lean-pattern-transpose-pair-v2"
REPAIR_V1 = ROOT/"c3333-pattern-adjacent-pair-fallback-v1"
REPAIR = ROOT/"c3333-pattern-adjacent-pair-fallback-v2"
SPLIT = ROOT/"c3333-pattern-modular-v1"
DEST = ROOT/"hosted-lean-bridges-v11"
OLD_STAGE_PIN = "f4388cb6017f0d5d8dd43a3edfe3ec7a0f80e45c8046dd9f4aff6004efa7dd3c"
PAIR_V1_MF = "bfde392e26dab41d025fa0980df9ed7fbdc5db378b851057c83069692098da38"
PAIR_MANIFEST = "62de6ba4051b0ae81ab4e433d74888d5069ec51f13ca30de29ef123b93569122"
REPAIR_V1_MF = "7736722a147525e80b20e533e4eeb985529546fbf3b7aa969b7151cc606b5264"
REPAIR_MANIFEST = "f90a64ab678d01dcdf386bc22b009de895af463a956b220273f0d56e3ce9d2dc"
POST_RUN, POST_JOB = 47302215644, 144936314632
POST_HEAD = "321e000a60b88542c8bc4ea23539cc860f6d9756"
POST_RAW = "e16ecfd16baf971ff6be564b061090f28a96af1d1d3b64d1ea0cd2ce00b20bf4"
PAIR_V1_RUN, PAIR_V1_JOB = 47304422226, 144943697456
PAIR_V1_RAW = "150f0eca823be8cdcaaad63715fe1977eff8cd5dfd4098a536863d20e436aae6"
PAIR_RUN, PAIR_JOB = 47306354704, 144950246919
PAIR_V1_HEAD = "92fe3b881d9dd82cc546dffa28920de1ab921823"
PAIR_HEAD = "dea2cc7015520545337069462cb853ec38e24655"
FULL_PIN = "8f147b0d4d837f4aff8799b794325ee59729f0a0352822edb9c6860d00dc506d"
TRANSPOSE = "PatternTranspose35Review"
MODULAR_PIN = "e42ae5471aa8913e1043741999cc1dc8366d488d3c26b3bff3a81d4f25de6778"
CAPS = [110,240,90,180,90,60,130]
ALLOWED = {"propext","Classical.choice","Quot.sound"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def write_json(path,obj):
    path.write_text(json.dumps(obj,indent=2)+"\n")


def load(path,name):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def old_stage():
    path=ROOT/"prepare_modular_bridge_stage.py"
    assert sha(path.read_bytes())==OLD_STAGE_PIN
    return load(path,"immutable_stage_plan")


def observation(packet,run,job,head,receipt_pin,ok,expected_reports):
    if not re.fullmatch(r"[0-9a-f]{64}",receipt_pin or ""):
        raise ValueError("Pin the actual completed raw receipt SHA-256")
    obs=ROOT/"bridge-observations"/str(run)
    path={k:obs/f for k,f in {
        "receipt":"recovered/research-helper-receipt.json","recovery":"recovered/receipt-readback.json",
        "artifact_integrity":"artifact-integrity.json","identity":"expected-identity.json",
        "run":"run.json","job":"job.json"}.items()}
    raw,rec,integ,ident,run_obj,job_obj=(read(f) for f in path.values())
    outcome="success" if ok else "failure"
    assert run_obj["status"]==job_obj["status"]=="completed" and run_obj["conclusion"]==job_obj["conclusion"]==outcome
    assert run_obj["id"]==job_obj["run_id"]==rec["run_id"]==integ["run_id"]==ident["run_id"]==run
    assert job_obj["id"]==rec["job_id"]==ident["job_id"]==job
    assert run_obj["head_sha"]==job_obj["head_sha"]==raw["evidence_commit"]==rec["commit"]==integ["commit"]==head
    assert rec["expected_identity"]==ident and sha(path["receipt"].read_bytes())==rec["receipt_sha256"]==integ["raw_receipt_sha256"]==receipt_pin
    req=read(packet/"helper-request.json")
    assert run_obj["path"]==ident["workflow_path"]==req["publication"]["workflow_path"]
    assert raw["request_sha256"]==rec["input_sha256"]["request"]==sha((packet/"helper-request.json").read_bytes())
    assert raw["packet_kind"]==req["packet_kind"] and raw["packet_revision"]==req["packet_revision"]==(2 if packet==PAIR else 1)
    assert raw["pins"]==req["pins"] and raw["pinned_inputs_verified"] is True
    assert raw["helper_check_passed"] is ok and raw["kernel_compile_success"] is ok and raw["axioms_allowed"] is ok
    assert rec["passed"] is ok and len(rec["gates"])==23 and all(v is True for v in rec["gates"].values()) is ok
    assert (not rec["failed_gates"]) is ok and (not rec["module_failures"]) is ok
    assert integ["integrity_passed"] is True and integ["hosted_helper_check_passed"] is ok
    assert all(integ[k] is True for k in ("exact_console_receipt_matches_artifact","compile_ledger_exactly_matches",
               "all_source_and_stdout_stderr_hashes_match","all_successful_olean_hashes_match","request_driver_shell_match_frozen_packet"))
    scope="all_modules" if ok else "successful_modules_only"
    ledger=raw["compile_ledger"]
    assert ledger["all_modules_compiled"] is ok and raw["diagnostic_audit_scope"]==ledger["audit_scope"]==integ["audit_scope"]==scope
    assert ledger["audit"]["kernel_compile_success"] and ledger["audit"]["module"]=="A214294IndependentHelperAudit"
    assert raw["observed_axiom_report_count"]==integ["axiom_report_count"]==expected_reports
    assert raw["module_count"]==len(req["modules"]) and raw["theorem_count"]==req["total_theorem_count"]
    assert not raw["duplicate_axiom_reports"] and not raw["audit_json_parse_error_lines"]
    assert not raw["diagnostic_skipped_modules"] and not integ["skipped_modules"]
    aud, names, failed=[],[],[]
    for m,row in zip(req["modules"],ledger["modules"],strict=True):
        assert row["module"]==m["name"] and row["source_sha256"]==raw["source_sha256"][m["name"]]==m["sha256"]
        assert sha((packet/m["source"]).read_bytes())==m["sha256"]
        if row["kernel_compile_success"] is True:
            assert row["exit_code"]==0 and row["stopped_for"] is None and row["olean_sha256"]
            assert not row["compiler_errors"] and not row["json_parse_error_lines"]
            aud.append(m["name"])
            names.extend(m["declarations"])
        else:
            failed.append(m["name"])
    assert raw["diagnostic_failed_modules"]==integ["failed_modules"]==failed
    assert ledger["audit_module_names"]==aud and ledger["audit_theorem_names"]==names
    all_names=[n for m in req["modules"] for n in m["declarations"]]
    assert len(names)==len(set(names))==expected_reports and set(raw["axioms"])==set(names)
    assert set(raw["missing_axiom_reports"])==set(all_names)-set(names) and all(set(a)<=ALLOWED for a in raw["axioms"].values())
    info={k+"_sha256":sha(path[k].read_bytes()) for k in ("receipt","recovery","artifact_integrity")}
    info.update(run_id=run,job_id=job,evidence_commit=head,artifact_sha256=integ["zip_sha256"],
                required_reports=req["total_theorem_count"],observed_reports=expected_reports,audit_scope=scope,
                helper_check_passed=ok,diagnostic_only=True,full_pattern_reports_credited=0,successful_modules=aud,failed_modules=failed)
    return info,ledger,req


def plan():
    original=old_stage()
    parent,modules,sources=original.plan()
    original.verify_packet_files(PAIR,PAIR_MANIFEST)
    original.verify_packet_files(REPAIR,REPAIR_MANIFEST)
    original.verify_packet_files(REPAIR_V1,REPAIR_V1_MF)
    original.verify_packet_files(PAIR_V1,PAIR_V1_MF)
    v1,prior_ledger,_=observation(PAIR_V1,PAIR_V1_RUN,PAIR_V1_JOB,PAIR_V1_HEAD,PAIR_V1_RAW,False,68)
    assert v1["failed_modules"]==["PatternTransposePairSliceReview"]
    assert v1["artifact_integrity_sha256"]=="160cb0854d529dcc8424a71eef2b724fb4796a991e2b7c420dee2b259337a5df"
    old_pair_row=prior_ledger["modules"][-1]
    error,=old_pair_row["compiler_errors"]
    assert old_pair_row["exit_code"]==1 and error["pos"]=={"line":62,"column":14}
    assert old_pair_row["cgroup_memory_events_before"]==old_pair_row["cgroup_memory_events_after"]
    info,ledger,req=observation(POST,POST_RUN,POST_JOB,POST_HEAD,POST_RAW,False,72)
    assert info["required_reports"]==73 and info["failed_modules"]==["PatternTransposeSliceReview"]
    siblings=["PatternBoundsSliceReview","PatternNoFixedSliceReview","PatternFlagsSliceReview"]
    assert info["successful_modules"][3:]==siblings
    failed=ledger["modules"][4]
    assert failed["exit_code"]==-9 and failed["stopped_for"] is None and not failed["compiler_errors"]
    assert "oom_kill 0\n" in failed["cgroup_memory_events_before"] and "oom_kill 1\n" in failed["cgroup_memory_events_after"]
    info["accepted_sibling_declarations"]=[n for m in req["modules"] if m["name"] in siblings for n in m["declarations"]]
    assert len(info["accepted_sibling_declarations"])==4
    full=(REPAIR/"PatternNormalization35Review.lean").read_bytes()
    frag=(REPAIR/"adjacent.lean.fragment").read_bytes()
    original_src=(BASE/"derived/PatternNormalization35Review.lean").read_bytes()
    replay=read(REPAIR_V1/"ROW-REPLAY.json")
    start,end=replay["original_source_replacement_bytes"]
    old=original_src[start:end]
    assert sha(full)==FULL_PIN and sha(frag)=="ae92211850f1aa4852c13a0c6013c76eec9c9c4fee93e479b7c47171ac145f26" and full==original_src[:start]+frag+original_src[end:]
    m=next(m for m in modules if m["name"]==TRANSPOSE)
    text=sources[m["source"]]
    assert text.count(old)==1 and m["imports"]==["PatternCatalogIndex35Review"]
    fixed=text.replace(old,frag,1)
    assert sha(fixed)==MODULAR_PIN and len(fixed)==5473
    assert (REPAIR/"PatternTransposePairSliceReview.lean").read_bytes().count(frag)==1
    m.update(sha256=MODULAR_PIN,bytes=len(fixed),local_review_source=str((REPAIR/"adjacent.lean.fragment").relative_to(ROOT)),
             original_split_sha256=sha(text),repair_source_manifest_sha256=REPAIR_MANIFEST,source_status="uncompiled_repaired_original_namespace")
    sources[m["source"]]=fixed
    def body(data):
        return data.split(b"namespace Packing35.PatternNormalizationReview\n",1)[1].split(b"#print axioms ",1)[0]
    assert b"".join(body(sources[x["source"]]) for x in modules[-7:])==body(full)
    assert all(sources[x["source"]]==(SPLIT/x["source"]).read_bytes() for x in modules[-7:] if x["name"]!=TRANSPOSE)
    names=[n for x in modules for n in x["declarations"]]
    assert names==[n for x in parent["modules"] for n in x["declarations"]] and len(set(names))==191
    assert sum(CAPS)==900 and len(modules)==18
    return parent,modules,sources,info,v1


def successful_pair(receipt_pin):
    old_stage().verify_packet_files(PAIR,PAIR_MANIFEST)
    info,ledger,req=observation(PAIR,PAIR_RUN,PAIR_JOB,PAIR_HEAD,receipt_pin,True,69)
    assert req["total_theorem_count"]==69 and req["repair_source_manifest_sha256"]==REPAIR_MANIFEST
    assert req["previous_post12_failure"]["raw_receipt_sha256"]==POST_RAW and req["new_mathematical_credit"]==0
    assert info["successful_modules"]==["Geometry35","PhysicalSymmetry35Review","PatternPrefixLReview","PatternTransposePairSliceReview"]
    row=ledger["modules"][-1]
    assert row["source_sha256"]=="f5f1747b8314eef11d0ef964c3895b0656c3154ac4679f22ef944e87f38ecea1" and row["timeout_seconds"]==180
    assert req["previous_pair_failure"]["receipt_sha256"]==PAIR_V1_RAW
    info["repaired_diagnostic_elapsed_seconds"]=row["elapsed_seconds"]
    return info


def materialize(parent,modules,sources,siblings,v1,gate):
    assert not DEST.exists(), "Refusing to overwrite a staged full request"
    orig=old_stage()
    previous_driver=orig.driver_at(BASE)
    caps=CAPS
    seconds = {m["name"]:previous_driver.MODULE_SECONDS[m["name"]] for m in modules[:-7]}
    seconds.update(dict(zip([m["name"] for m in modules[-7:]],caps,strict=True)))
    r = {k:parent[k] for k in ["schema_version","target","packet_kind","research_helpers_only","pins","new_theorem_count","dependency_theorem_count",
          "total_theorem_count","missing_obligation","official_checked","full_root_accepted","publication_ready","new_modules_kernel_checked","hosted_job_started",
          "diagnostic_continuation","preserves_all_original_189_reports","additional_helper_declarations","all_191_report_names_retained"]}
    r.update(packet_revision=11,modules=modules,publication={**parent["publication"],"remote_packet":parent["publication"]["remote_packet"].replace(BASE.name,DEST.name)},
        previous_full_run=orig.V8_RUN,previous_false_receipt_sha256=orig.V8_RAW,successful_adjacent_pair_diagnostic=gate,
        previous_post12_sibling_evidence=siblings,previous_pair_v1_failure=v1,repair_source_manifest_sha256=REPAIR_MANIFEST,repaired_full_candidate_sha256=FULL_PIN,repaired_transpose_module_sha256=MODULAR_PIN,
        accepted_dependency_modules=11,accepted_dependency_reports=165,original_pattern_modules_pending=7,original_pattern_reports_pending=26,
        unchanged_all_191_names=True,full_pattern_module_checked=False,diagnostic_reports_added_to_full_inventory=0,
        resource_policy=dict(module_seconds=seconds,combined_pattern_cap_seconds=sum(caps),prior_pattern_cap_seconds=900,
                             global_source_seconds=1320,audit_reserve_seconds=180,global_seconds=1500,memory="6g",cpus=2))
    driver = (BASE/"run_hosted.py").read_text()
    lines = driver.splitlines(keepends=True)
    assignments = {"MODULE_HASHES":{m["name"]:m["sha256"] for m in modules},"MODULE_IMPORTS":{m["name"]:m["imports"] for m in modules},
                   "MODULE_SECONDS":seconds,"PACKET_REVISION":11}
    replacements = {}
    for node in ast.parse(driver).body:
        if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in assignments:
            key = node.targets[0].id
            replacements["".join(lines[node.lineno-1:node.end_lineno])] = key+" = "+json.dumps(assignments[key],indent=4)+"\n"
    replacements.update({"Expected the isolated hosted bridge v8 request":"Expected the isolated hosted bridge v11 request",
        "The prior successful V4 receipt applies only to its exact previous sources; all twelve modules and all 191 reports must pass again in this job.":
        "All eighteen exact modules and all 191 original-namespace reports must pass in this full request. The separate diagnostic contributes no original-namespace acceptance."})
    for old,new in replacements.items():
        assert driver.count(old) == 1
        driver = driver.replace(old,new,1)
    wf = (BASE/"replay.yml").read_text().replace(BASE.name,DEST.name)
    root = r["publication"]["remote_packet"]
    trigger = "      - "+root+"/derived/PatternNormalization35Review.lean\n"
    assert wf.count(trigger) == 1
    wf = wf.replace(trigger,"".join("      - "+root+"/"+m["source"]+"\n" for m in modules[-7:]))
    with TemporaryDirectory(dir=ROOT,prefix="pattern-modular-stage-") as tmp:
        out = Path(tmp)/DEST.name
        for d in ["derived","review","reference"]:
            (out/d).mkdir(parents=True)
        for name,data in sources.items():
            (out/name).write_bytes(data)
        for file in ["run_hosted.sh","reference/pinned-statement.lean","reference/lake-manifest.json"]:
            (out/file).write_bytes((BASE/file).read_bytes())
        (out/"run_hosted.py").write_text(driver)
        (out/"replay.yml").write_text(wf)
        write_json(out/"helper-request.json",r)
        staged_driver = orig.driver_at(out)
        assert staged_driver.request(out) == r
        audit = staged_driver.audit_source(r)
        names = [n for m in parent["modules"] for n in m["declarations"]]
        assert re.findall(r"^#print axioms (\S+)$",audit,re.M) == names
        (out/"review/A214294IndependentHelperAudit.lean").write_text(audit)
        write_json(out/"review/conditional-stage.json",dict(status="UNSEALED_PENDING_INDEPENDENT_FULL_REQUEST_REVIEW",
            baseline_manifest_sha256=orig.BASE_MANIFEST,split_inventory_sha256=orig.SPLIT_INVENTORY,
            successful_pair=gate,post12_partial=siblings,full_result_observed=False,full_191_accepted=False,
            previous_eleven_sources_preserved=True,all_191_original_names_required=True))
        assert not DEST.exists()
        out.rename(DEST)
    return {"unsealed_packet":DEST.name,"required_modules":18,"required_reports":191,"pattern_seconds":caps,
            "combined_pattern_cap":sum(caps),"request_sha256":sha((DEST/"helper-request.json").read_bytes())}


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--materialize",action="store_true")
    cli.add_argument("--receipt-sha256")
    args=cli.parse_args()
    request,modules,sources,siblings,v1=plan()
    out={"status":"DRY_PLAN_ONLY","destination":DEST.name,"original_counts":[18,191],
         "accepted_dependencies":[11,165],"original_namespace_reports_pending":26,
         "required_pair_run":PAIR_RUN,"required_pair_job":PAIR_JOB,"required_pair_head":PAIR_HEAD,"required_pair_all_modules_counts":[4,69],
         "previous_pair_v1_failure":v1["receipt_sha256"],"post12_siblings":siblings["accepted_sibling_declarations"],"sibling_receipt_sha256":POST_RAW,
         "repaired_full_candidate_sha256":FULL_PIN,"repaired_transpose_module_sha256":MODULAR_PIN,
         "parts":[{"module":m["name"],"sha256":m["sha256"],"reports":len(m["declarations"]),"seconds":t}
                  for m,t in zip(modules[-7:],CAPS,strict=True)],
         "combined_pattern_seconds":sum(CAPS),"source_seconds":1320,"audit_seconds":180,"memory":"6g","cpus":2,
         "full_191_accepted":False,"official_checked":False,"full_root_accepted":False}
    if args.materialize:
        gate=successful_pair(args.receipt_sha256)
        out.update(materialize(request,modules,sources,siblings,v1,gate),status="UNSEALED_STAGED_FOR_REVIEW")
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
