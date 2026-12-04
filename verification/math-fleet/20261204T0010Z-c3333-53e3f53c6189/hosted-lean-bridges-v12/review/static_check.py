"""Check the single repaired module, genuine V11 ledger and exact V12 runtime delta."""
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
PACKET=Path(__file__).resolve().parents[1]
ROOT=PACKET.parent
BASE=ROOT/"hosted-lean-bridges-v11"
SOURCE=ROOT/"c3333-pattern-final-normalization-repair-v1"
BASE_PIN="6e7eafa5e3824063183b6018445f4f8eca7dab6cd663b3aa7a4354a08792b261"
SOURCE_PIN="69ca3fd1e5546b542ffe5849c90d23e5946f0545904120497966221845940846"
ADAPTER="prepare_repaired_modular_v12_completed_results.py"
ADAPTER_PIN="0f4c659dba03d72eb2e780f6d9f2cf523731471e8cd5a66c1490ce5ca24fc70d"


def meta(f):
    data=f.read_bytes()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}


def read(f):return json.loads(f.read_bytes())


def manifest(folder,pin=None):
    file=folder/"MANIFEST.json"
    if pin:assert meta(file)["sha256"]==pin
    seen=set()
    for r in read(file)["files"]:
        p=Path(r["path"])
        assert not p.is_absolute() and ".." not in p.parts and str(p) not in seen
        seen.add(str(p))
        f=folder/p
        assert f.is_file() and not f.is_symlink() and meta(f)=={k:r[k] for k in ("bytes","sha256")}
    assert seen|{"MANIFEST.json"}=={str(f.relative_to(folder)) for f in folder.rglob("*") if f.is_file()}
    return meta(file)


def load(file,name):
    sp=importlib.util.spec_from_file_location(name,file)
    obj=importlib.util.module_from_spec(sp)
    sp.loader.exec_module(obj)
    return obj


def check():
    if not __debug__:raise RuntimeError("Use Python assertions enabled")
    manifest(BASE,BASE_PIN)
    manifest(SOURCE,SOURCE_PIN)
    r=read(PACKET/"helper-request.json")
    b=read(BASE/"helper-request.json")
    assert r["final_normalization_source_manifest_sha256"]==SOURCE_PIN
    assert r["accepted_dependency_modules"]==17 and r["accepted_dependency_reports"]==183
    assert r["original_pattern_modules_pending"]==1 and r["original_pattern_reports_pending"]==8
    assert [r[k] for k in ("total_theorem_count","new_theorem_count","dependency_theorem_count")]==[191,138,53]
    assert r["new_modules_kernel_checked"] is False and r["hosted_job_started"] is False
    assert (r["new_modules_kernel_checked"],r["official_checked"],r["full_root_accepted"],r["publication_ready"])==(False,False,False,False)
    assert r["resource_policy"]==b["resource_policy"]
    assert r["publication"]=={**b["publication"],"remote_packet":b["publication"]["remote_packet"].replace(BASE.name,PACKET.name)}
    assert meta(ROOT/ADAPTER)["sha256"]==ADAPTER_PIN
    profile=load(ROOT/ADAPTER,"v12_exact_archive_profile")
    names=profile.exact_profile(r)
    assert names==[n for m in b["modules"] for n in m["declarations"]] and len(set(names))==191
    obs=ROOT/"bridge-observations/47307224294";ref=PACKET/"reference"
    for label,f in (("failed-v11-receipt","recovered/research-helper-receipt.json"),("v11-integrity","artifact-integrity.json"),
                    ("v11-recovery","recovered/receipt-readback.json"),("v11-identity","expected-identity.json")):
        assert (ref/(label+".json")).read_bytes()==(obs/f).read_bytes()
    raw,recovery,integ=read(ref/"failed-v11-receipt.json"),read(ref/"v11-recovery.json"),read(ref/"v11-integrity.json")
    assert raw["pinned_inputs_verified"] is True and raw["pins"]==b["pins"]
    assert recovery["expected_identity"]==read(ref/"v11-identity.json") and len(recovery["gates"])==23 and recovery["failed_gates"]
    assert integ["exact_console_receipt_matches_artifact"] and integ["request_driver_shell_match_frozen_packet"]
    rows=raw["compile_ledger"]["modules"]
    assert len(rows)==18 and all(m["kernel_compile_success"] and m["olean_sha256"] and not m["compiler_errors"] for m in rows[:-1])
    assert all(r["modules"][i]["most_recent_successful_module_run_id"]==47307224294 for i in range(17))
    assert [x["pos"]["line"] for x in rows[-1]["compiler_errors"]]==[51,86,86,87,97,97,97,110]
    assert rows[-1]["elapsed_seconds"]==3.8034964679999916 and rows[-1]["timeout_seconds"]==130
    assert rows[-1]["cgroup_memory_events_before"]==rows[-1]["cgroup_memory_events_after"] and "oom_kill 0\n" in rows[-1]["cgroup_memory_events_after"]
    assert raw["compile_ledger"]["audit"]["kernel_compile_success"] and raw["compile_ledger"]["audit_module_names"]==[m["name"] for m in r["modules"][:-1]]
    assert raw["missing_axiom_reports"]==sorted(r["modules"][-1]["declarations"]) and not raw["duplicate_axiom_reports"] and not raw["audit_json_parse_error_lines"]
    old=(BASE/"run_hosted.py").read_text()
    for a,z in ((b["modules"][-1]["sha256"],r["modules"][-1]["sha256"]),("PACKET_REVISION = 11","PACKET_REVISION = 12"),
                ("Expected the isolated hosted bridge v11 request","Expected the isolated hosted bridge v12 request")):
        assert old.count(a)==1
        old=old.replace(a,z,1)
    assert (PACKET/"run_hosted.py").read_text()==old
    for f in ("run_hosted.sh","reference/pinned-statement.lean","reference/lake-manifest.json","review/A214294IndependentHelperAudit.lean"):
        assert (PACKET/f).read_bytes()==(BASE/f).read_bytes()
    wf=(PACKET/"replay.yml").read_text()
    assert wf==(BASE/"replay.yml").read_text().replace(BASE.name,PACKET.name)
    cfg=yaml.load(wf,Loader=yaml.BaseLoader)
    remote=r["publication"]["remote_packet"]
    paths=["run_hosted.py","run_hosted.sh","helper-request.json",*[m["source"] for m in r["modules"]],"reference/pinned-statement.lean","reference/lake-manifest.json"]
    assert cfg["on"]["push"]["paths"]==[r["publication"]["workflow_path"]]+[remote+"/"+p for p in paths] and len(paths)==23
    assert cfg["concurrency"]["cancel-in-progress"]=="false" and cfg["name"]=="C3333 independent Lean bridges"
    for f in PACKET.rglob("*.py"):ast.parse(f.read_text())
    for f in PACKET.rglob("*.json"):read(f)
    subprocess.run(["bash","-n",str(PACKET/"run_hosted.sh")],check=True,timeout=10)
    assert all(f.suffix not in {".zip",".gz"} and not f.is_symlink() for f in PACKET.rglob("*"))
    drv=load(PACKET/"run_hosted.py","frozen_v12_driver")
    assert drv.request(PACKET)==r and drv.audit_source(r)==(PACKET/"review/A214294IndependentHelperAudit.lean").read_text()
    assert (drv.ORIGINAL_MODULES,drv.COMPILE_SECONDS,drv.AUDIT_SECONDS)==(["Geometry35","Sinz35","Encoding35"],1500,180)
    assert drv.MODULE_SECONDS==r["resource_policy"]["module_seconds"] and sum(list(drv.MODULE_SECONDS.values())[-7:])==900
    assert drv.ALLOWED_AXIOMS=={"propext","Classical.choice","Quot.sound"}
    return {"status":"STATIC_PASS","checks":["predecessor_and_source_manifest","genuine_V11_17_of_18_and_183_of_191",
            "verified_artifact_and_eight_compiler_errors","seventeen_accepted_source_files_identical",
            "one_proof_branch_and_alpha_rename_only","all_191_names_and_audit_source_identical","three_metadata_only_runtime_edits",
            "owned_workflow_24_exact_paths_prefix_only_and_unchanged_resources","strict_result_profile_and_syntax"],
            "module_count":18,"required_reports":191,"previously_accepted_modules":17,"previously_accepted_reports":183,
            "pending_final_module_reports":8,"combined_pattern_seconds":900,"source_seconds":1320,"audit_seconds":180,
            "full_kernel_result_observed":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path)
    cli.add_argument("--check-manifest",action="store_true")
    a=cli.parse_args()
    res=check()
    if a.check_manifest:res["manifest_checked"]=manifest(PACKET)
    msg=json.dumps(res,indent=2)+"\n"
    if a.output:a.output.write_text(msg)
    print(msg,end="")
