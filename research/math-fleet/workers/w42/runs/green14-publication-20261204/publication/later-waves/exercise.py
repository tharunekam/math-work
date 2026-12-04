"""Exercise exact occupancy, foreign holds and same-prefix siblings against local Git fixtures."""
import json
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from prepare import LocalGit, check, load, registered, save

root=Path.cwd()
here=Path(__file__).resolve().parent
sample=load(here/"preview/wave3/plan.json")
rows={int(k):v for k,v in sample["files"].items()}
source_repo=root/"w42_green14_wave1_prep/canonical.git"
base=sample["canonical"]
ready_base=sample["candidate"]["parent"]
with TemporaryDirectory(dir=here) as name:
    tmp=Path(name)
    src=tmp/"source.git"
    subprocess.run(["git","init","--bare","-q",src],check=True)
    (src/"objects/info/alternates").write_text(str((here/"preview/wave3/objects.git/objects").resolve())+"\n"+str((source_repo/"objects").resolve())+"\n")
    drv=LocalGit(src,tmp);drv.env["GIT_AUTHOR_DATE"]=drv.env["GIT_COMMITTER_DATE"]="2026-12-04T22:00:00Z"
    fixture_blob=drv.cmd("hash-object","-w","--stdin",raw=b"synthetic occupancy fixture, never uploaded\n")
    def base_with(path,blob):
        tree=drv.overlay(ready_base,[{"path":path,"git_blob":blob}])
        return drv.cmd("commit-tree",tree,"-p",ready_base,"-m","LOCAL TEST FIXTURE")
    (src/"objects/info/alternates").write_text((src/"objects/info/alternates").read_text()+str((drv.repo/"objects").resolve())+"\n")
    cover_target=registered(rows[11237]);h4_root=registered(rows[11237]).split(".H4.R1.")[0]+".H4"
    cover=base_with("proofs/"+cover_target+".lean",fixture_blob)
    sibling=base_with("proofs/"+h4_root+"0.lean",fixture_blob)
    prior_path=rows[11246]["prerequisite"]["path"]
    conflict=base_with(prior_path,fixture_blob)
    landed=base_with(rows[11246]["path"],rows[11246]["git_blob"])
    cases=[
        ("empty-current",base,[],None,[]),
        ("full-simulated",ready_base,["--simulate"],list(rows),[]),
        ("held-w10-only",ready_base,["--simulate","--hold","11229"],[n for n in rows if n!=11229],[11229]),
        ("covered-exact-group",cover,["--simulate"],[n for n in rows if n not in [11237,11197,11198,11199,11200]],[11237,11197,11198,11199,11200]),
        ("similar-sibling-h40",sibling,["--simulate"],list(rows),[]),
        ("changed-shared-parent",conflict,["--simulate"],[n for n in rows if n not in [11246,11247,11219,11220,11221,11228,11229,11230,11231]],[11246,11247]),
        ("already-landed-reducer",landed,["--group","11246"],[11219,11220,11221],[11246]),
        ("independent-ready-group",ready_base,["--group","11237"],[11237,11197,11198,11199,11200],[])]
    def run_case(case):
        label,rev,options,expect,skipped=case;out=tmp/label
        proc=subprocess.run([sys.executable,here/"prepare.py","3",rev,"--canonical-repo",src,"--output",out,*options],capture_output=True,text=True)
        check(proc.returncode==0,(label,proc.stderr[-1200:]))
        plan=load(out/"plan.json");check(set(plan["included"])==set(expect or []),(label,plan["included"]));check((out/"pr-body.md").exists()==bool(expect),(label,"draft"))
        return {"case":label,"fixture_commit":rev,"included":plan["included"],"checked_skips":{n:plan["dispositions"][str(n)] for n in skipped},
                "branch_object_created":bool(plan["candidate"]),"pr_body_written":(out/"pr-body.md").exists()}
    with ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(run_case,cases))
    durable=tmp/"durable"
    durable.mkdir()
    subprocess.run(["git","init","-q",durable],check=True)
    run_dir=durable/"run"
    (run_dir/"recovery-graph").mkdir(parents=True)
    shutil.copy(root/"green14_wave3_prep/recovery-dag.json",run_dir/"recovery-graph")
    check_dir=run_dir/"wave3-recheck";check_dir.mkdir()
    shutil.copy(next((root/"green14_wave3_check").rglob("request.json")),check_dir)
    members=[11237,11197,11198,11199,11200]
    for n in members:
        raw=next((root/"green14_wave3_recovery").glob(f"run-*/attempt-*/{n}/audited-receipt.json")).parent
        receipt=load(raw/"audited-receipt.json")
        dest=check_dir/"official-results"/str(receipt["run"])/str(n)
        (dest/str(n)).mkdir(parents=True)
        for fname in ("artifact.zip","artifact-meta.json","audited-receipt.json"):
            os.link(raw/fname,dest/fname)
        for fname in ("source.lean","verdict.json"):
            os.link(raw/"artifact"/str(n)/fname,dest/str(n)/fname)
    subprocess.run(["git","-C",durable,"add","run"],check=True)
    subprocess.run(["git","-C",durable,"-c","user.name=Local exercise","-c","user.email=dry@localhost","commit","-q","-m","Local layout exercise"],check=True)
    candidate=tmp/"from-durable"
    proc=subprocess.run([sys.executable,here/"prepare.py","3",ready_base,"--canonical-repo",src,"--output",candidate,
        "--group","11237","--run-dir",run_dir],capture_output=True,text=True)
    check(proc.returncode==0,proc.stderr[-1200:]);test=load(candidate/"plan.json")
    check(set(test["included"])==set(members) and len(test["audited"])==5,"W42 layout did not reproduce five receipts")
    check(all("immutable_verdict_url" not in a for a in test["audited"].values()),"Invented upstream link for an untracked local fixture")
    results.append({"case":"portable-published-w42-file-layout","fixture_commit":ready_base,"included":test["included"],
                    "verified_raw_zips":len(test["audited"]),"branch_object_created":True,"pr_body_written":True})
    missing=11198
    review=next(check_dir.rglob(str(missing)+"/audited-receipt.json"))
    review.unlink()
    partial=tmp/"one-sibling-pending"
    proc=subprocess.run([sys.executable,here/"prepare.py","3",ready_base,"--canonical-repo",src,"--output",partial,
        "--group","11237","--run-dir",run_dir],capture_output=True,text=True)
    check(proc.returncode==0,proc.stderr[-1200:]);test=load(partial/"plan.json")
    check(set(test["included"])==set(members)-{missing},"An unverified sibling blocked independent files")
    check(test["dispositions"][str(missing)]["status"]=="pending_fresh_audit","Missing leaf was not held")
    results.append({"case":"one-pending-sibling-three-proofs-plus-parent-ready","fixture_commit":ready_base,
                    "included":test["included"],"absent_audit":missing,"held_reason":"pending_fresh_audit","closure_claimed":False})
    parent=next(check_dir.rglob("11237/audited-receipt.json"))
    parent.unlink()
    unready=tmp/"parent-also-pending"
    proc=subprocess.run([sys.executable,here/"prepare.py","3",ready_base,"--canonical-repo",src,"--output",unready,
        "--group","11237","--run-dir",run_dir],capture_output=True,text=True)
    check(proc.returncode==0,proc.stderr[-1200:]);test=load(unready/"plan.json")
    check(not test["included"] and all(test["dispositions"][str(k)]["status"]=="missing_prerequisite" for k in members[1:]),"Pending reduction must still gate proofs")
    results.append({"case":"pending-parent-still-blocks-checked-children","fixture_commit":ready_base,"included":[],
                    "absent_reduction_audit":11237,"proofs_blocked":members[1:]})
save(here/"routing-exercise.json",{"fixtures":"Local synthetic commits exercise routing only. None was published or used as an upstream acceptance record.","source_base":base,"results":results})
print(len(results),"routing cases passed")
