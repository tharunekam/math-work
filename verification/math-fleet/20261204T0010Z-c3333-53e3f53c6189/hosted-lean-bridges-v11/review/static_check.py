#!/usr/bin/env python3
"""Check and seal the original-namespace modular full bridge after its 4/69 prerequisite."""
import argparse
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import yaml

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve()
ROOT=HERE.parent if HERE.name!="static_check.py" else HERE.parents[2]
PACKET=ROOT/"hosted-lean-bridges-v11"
BASE=ROOT/"hosted-lean-bridges-v8"
STAGE="prepare_repaired_modular_v11_stage.py"
STAGE_PIN="39b07cd9ae603d2c358fb9578f44c09281402ca49270315afb285b62ee3dc6c6"
PROFILE="prepare_repaired_modular_v11_completed_results.py"
PROFILE_PIN="55fffa346324f333b51d0bb9e14145b9cc36bd12cdf7e40b0ba4237c013c4996"
ALLOWED={"propext","Classical.choice","Quot.sound"}


def meta(file):
    data=file.read_bytes()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}


def read(file):
    return json.loads(file.read_bytes())


def save(file,value):
    file.write_text(json.dumps(value,indent=2)+"\n")


def load(file,name,pin):
    assert meta(file)["sha256"]==pin
    sp=importlib.util.spec_from_file_location(name,file)
    obj=importlib.util.module_from_spec(sp)
    sp.loader.exec_module(obj)
    return obj


def check():
    if not __debug__:raise RuntimeError("Assertions are required")
    s=load(ROOT/STAGE,"v11_conditional_stage",STAGE_PIN)
    profile=load(ROOT/PROFILE,"v11_archival_profile",PROFILE_PIN)
    parent,modules,sources,siblings,v1=s.plan()
    r=read(PACKET/"helper-request.json")
    pair=s.successful_pair(r["successful_adjacent_pair_diagnostic"]["receipt_sha256"])
    assert pair==r["successful_adjacent_pair_diagnostic"] and siblings==r["previous_post12_sibling_evidence"] and v1==r["previous_pair_v1_failure"]
    assert r["modules"]==modules and all((PACKET/p).read_bytes()==data for p,data in sources.items())
    names=profile.exact_profile(r)
    assert len(names)==191 and len(modules)==18
    assert r["official_checked"] is False and r["full_root_accepted"] is False and r["publication_ready"] is False
    assert r["research_helpers_only"] and r["new_modules_kernel_checked"] is False and r["full_pattern_module_checked"] is False
    baseline_driver=s.old_stage().driver_at(BASE)
    assert r["resource_policy"]["module_seconds"]=={**{m["name"]:baseline_driver.MODULE_SECONDS[m["name"]] for m in modules[:-7]},
        **dict(zip([m["name"] for m in modules[-7:]],s.CAPS,strict=True))}
    assert r["pins"]==parent["pins"] and r["publication"]=={**parent["publication"],"remote_packet":parent["publication"]["remote_packet"].replace(BASE.name,PACKET.name)}
    # Compare the full source text of the driver, including its strict acceptance
    # predicate, timeout handling, resource ledger, and partial audit sequencing.
    old=(BASE/"run_hosted.py").read_text()
    tree=ast.parse(old)
    values={"MODULE_HASHES":{m["name"]:m["sha256"] for m in modules},"MODULE_IMPORTS":{m["name"]:m["imports"] for m in modules},
            "MODULE_SECONDS":r["resource_policy"]["module_seconds"],"PACKET_REVISION":11}
    changes={}
    for node in tree.body:
        if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in values:
            name=node.targets[0].id
            changes[ast.get_source_segment(old,node)]=name+" = "+json.dumps(values[name],indent=4)
    changes["Expected the isolated hosted bridge v8 request"]="Expected the isolated hosted bridge v11 request"
    changes["The prior successful V4 receipt applies only to its exact previous sources; all twelve modules and all 191 reports must pass again in this job."]="All eighteen exact modules and all 191 original-namespace reports must pass in this full request. The separate diagnostic contributes no original-namespace acceptance."
    assert len(changes)==6
    for a,b in changes.items():
        assert old.count(a)==1
        old=old.replace(a,b,1)
    assert old==(PACKET/"run_hosted.py").read_text()
    for file in ["run_hosted.sh","reference/lake-manifest.json","reference/pinned-statement.lean"]:
        assert (PACKET/file).read_bytes()==(BASE/file).read_bytes()
    subprocess.run(["bash","-n",str(PACKET/"run_hosted.sh")],check=True,timeout=10)
    drv=s.old_stage().driver_at(PACKET)
    assert drv.request(PACKET)==r and drv.ALLOWED_AXIOMS==ALLOWED and drv.ORIGINAL_MODULES==["Geometry35","Sinz35","Encoding35"]
    assert drv.COMPILE_SECONDS==1500 and drv.AUDIT_SECONDS==180 and drv.MODULE_SECONDS==r["resource_policy"]["module_seconds"]
    assert drv.audit_source(r)==(PACKET/"review/A214294IndependentHelperAudit.lean").read_text()
    remote=r["publication"]["remote_packet"]
    prior=(BASE/"replay.yml").read_text().replace(BASE.name,PACKET.name)
    old_path="      - "+remote+"/derived/PatternNormalization35Review.lean\n"
    assert prior.count(old_path)==1
    expected=prior.replace(old_path,"".join("      - "+remote+"/"+m["source"]+"\n" for m in modules[-7:]),1)
    assert expected==(PACKET/"replay.yml").read_text()
    wf=yaml.load(expected,Loader=yaml.BaseLoader)
    triggers=["run_hosted.py","run_hosted.sh","helper-request.json",*[m["source"] for m in modules],"reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert len(triggers)==23 and wf["on"]["push"]["paths"]==[r["publication"]["workflow_path"]]+[remote+"/"+p for p in triggers]
    assert wf["concurrency"]["cancel-in-progress"]=="false"
    assert all(not f.is_symlink() and f.suffix not in {".zip",".gz"} for f in PACKET.rglob("*"))
    return {"status":"STATIC_PASS","checks":["genuine_V8_eleven_dependencies_165_allowed_reports","genuine_post12_three_siblings_four_reports_and_failed_transpose",
           "actual_V1_induction_type_error","actual_V2_complete_4_69_all23_gates_and_verified_artifact","whole_source_partition_matches_repaired_candidate",
           "all_191_original_names_in_order","only_transpose_part_changed_and_twelve_to_eighteen_modules","strict_driver_workflow_and_finalizer_delta",
           "exact_24_path_triggers_and_unchanged_resource_limits"],"module_count":18,"required_reports":191,"dependency_modules_previously_accepted":11,
           "dependency_reports_previously_accepted":165,"original_namespace_reports_pending":26,"new_diagnostic_reports_in_full_inventory":0,
           "combined_pattern_cap_seconds":900,"global_source_seconds":1320,"audit_seconds":180,"official_checked":False,
           "full_root_accepted":False,"publication_ready":False,"new_full_kernel_result_observed":False}


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--seal",action="store_true",help="Seal the previously authorized and staged positive-gated packet")
    cli.add_argument("--check-manifest",action="store_true")
    a=cli.parse_args()
    assert not(a.seal and a.check_manifest)
    static=check()
    mf=PACKET/"MANIFEST.json"
    if a.seal:
        assert HERE.parent==ROOT and not mf.exists()
        shutil.copyfile(HERE,PACKET/"review/static_check.py")
        save(PACKET/"STATIC_REVIEW.json",static)
        r=read(PACKET/"helper-request.json")
        (PACKET/"README.md").write_text(
            "# Full modular Pattern bridge\n\nThe seven original-namespace Pattern modules retain all 26 public statements. "
            "The transpose module contains the adjacent-pair proof and its private helpers. The six sibling source files retain their original split bytes.\n\n"
            "The eleven dependencies previously produced 165 reports in full V8. The repaired 4/69 diagnostic passed on the source imported by the isolated diagnostic. "
            "The complete 18-module request requires all 191 original reports in one audit. The 26 original-namespace Pattern reports remain pending. "
            "Saved-catalog membership and the other geometric premises remain explicit.\n\n"
            "The seven Pattern caps total 900 seconds. The container retains 6 GiB and two CPUs, with 1,320 seconds for source compilation and 180 seconds reserved for the audit.\n")
        ev=r["successful_adjacent_pair_diagnostic"]
        save(PACKET/"source-provenance.json",dict(prior_full_run=r["previous_full_run"],prior_full_false_receipt_sha256=r["previous_false_receipt_sha256"],
             previous_post12_sibling_evidence=r["previous_post12_sibling_evidence"],previous_pair_v1_failure=r["previous_pair_v1_failure"],
             successful_adjacent_pair_diagnostic=ev,repaired_full_candidate_sha256=r["repaired_full_candidate_sha256"],
             repaired_modular_transpose_sha256=r["repaired_transpose_module_sha256"],staging_script_sha256=STAGE_PIN,strict_result_profile_sha256=PROFILE_PIN))
        files=[{"path":str(f.relative_to(PACKET)),**meta(f)} for f in sorted(PACKET.rglob("*")) if f.is_file()]
        save(mf,dict(packet_kind=r["packet_kind"],revision=11,required_modules=18,required_reports=191,
             all_original_names_preserved=True,full_kernel_result_observed=False,official_checked=False,full_root_accepted=False,publication_ready=False,
             self_excluded="MANIFEST.json",files=files))
    if a.seal or a.check_manifest:
        listed=read(mf)["files"]
        assert len(listed)==len({m["path"] for m in listed})
        assert {m["path"] for m in listed}|{"MANIFEST.json"}=={str(f.relative_to(PACKET)) for f in PACKET.rglob("*") if f.is_file()}
        assert all(meta(PACKET/m["path"])=={k:m[k] for k in ("bytes","sha256")} for m in listed)
        assert read(PACKET/"STATIC_REVIEW.json")==static
        static["manifest_checked"]=meta(mf)
    print(json.dumps(static,indent=2))


if __name__=="__main__":
    main()
