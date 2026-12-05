"""Build the central signed-publisher intake from the finished W113 delivery.

Each entry contains the original upstream checker verdict and its exact
individual source. The source commit is the verified release on W113.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import urlencode
import zipfile

from publication import git, oid

WORKER="research/math-fleet/w113"
DEST="research/math-fleet/workers/w113/delivery"
ARCHIVE="verification/oma-publication"
READY=ARCHIVE+"/ready.json"
REPO="tharunekam/math-work"

def digest(data):return hashlib.sha256(data).hexdigest()

def bytes_verdict(z,target,wanted):
    names=set(z.namelist())
    prefix=Path(target).stem+"/" if "targets.txt" in names else ""
    data=z.read(prefix+"verdict.json")
    verdict=json.loads(data)
    lint=json.loads(z.read(prefix+"lint.json"))
    if (verdict.get("file")!=target or verdict.get("verdict")!="accepted" or lint.get("file")!=target
       or not lint.get("ok") or z.read(prefix+"exit-code.txt").strip()!=b"0"
       or z.read(prefix+"command.txt").decode().split()[:3]!=["bash","tools/check.sh",target]):
        raise ValueError("archived upstream verdict mismatch "+target)
    manifest=json.loads(z.read("manifest.json"))
    if manifest[target]!=wanted: raise ValueError("archived source digest mismatch "+target)
    checked=z.read("versions.txt").decode().splitlines()[0].strip()
    if not re.fullmatch(r"[0-9a-f]{40}",checked):raise ValueError("missing checked upstream revision")
    return data,checked

def add_verified(ready,plan,publication,rows,sources,raw_zips,upstream,commit,put):
    current={r["path"]:r for r in ready["files"]}
    if len(current)!=len(ready["files"]):raise ValueError("duplicate central archive paths")
    new=[]
    opened=set()
    for p in plan:
        status=publication.get(p["id"],{})
        if status.get("status") in {"SUBMITTED","MERGED","ALREADY_UPSTREAM"}:
            opened.update(p["paths"])
    archive_hashes={}
    for p in plan:
        for target in p["paths"]:
            if target in opened:continue
            info=rows[target]; expected=info["sha256"]
            if target in current:
                if current[target]["sha256"]!=expected:raise ValueError("different registered source for "+target)
                continue
            source=(sources/target).read_bytes()
            if digest(source)!=expected:raise ValueError("changed certified source "+target)
            zip_path=raw_zips/(str(info["zip_id"])+".zip")
            if zip_path not in archive_hashes:archive_hashes[zip_path]="sha256:"+digest(zip_path.read_bytes())
            if info["zip_sha256"]!=archive_hashes[zip_path]:raise ValueError("original upstream archive differs")
            with zipfile.ZipFile(zip_path) as z:verdict,checked=bytes_verdict(z,target,expected)
            path=ARCHIVE+"/"+target
            receipt=ARCHIVE+"/receipts/"+Path(target).stem+".json"
            put(path,source);put(receipt,verdict)
            record={"path":target,"kind":"new exact reduction" if target.startswith("reductions/") else "new exact proof",
                  "blob":oid(source),"sha256":expected,"source":path,"receipt":receipt,"receipt_sha256":digest(verdict),
                  "checked_against":checked,"compatible_release_base":upstream,"author_worker":"w113","source_branch":WORKER,"source_commit":commit,
                  "source_path":DEST+"/upstream-files/"+target,"source_archive":DEST+"/upstream-files.tar.xz",
                  "receipt_run":"https://github.com/"+REPO+"/actions/runs/"+str(info["run"]),
                  "receipt_zip_id":info["zip_id"],"receipt_zip_sha256":info["zip_sha256"]}
            ready["files"].append(record);current[target]=record;new.append(target)
    return new,sorted(opened)

def stage_checkout(repo,delivery,commit):
    repo=Path(repo);delivery=Path(delivery)
    registered=json.loads((delivery/"verified-manifest.json").read_bytes())
    plan=json.loads((delivery/"batch-plan.json").read_bytes())["batches"]
    publication=json.loads((delivery/"publication.json").read_bytes())["batches"]
    if not registered["full_H1"]["verified"]:raise ValueError("full H1 has no native verdict")
    branch="publisher-intake/w113-vega13-"+registered["source_archive_sha256"][:12]
    ref="refs/heads/"+branch
    git(repo,"fetch","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/main")
    base=git(repo,"rev-parse","FETCH_HEAD").stdout.decode().strip()
    ready=json.loads(git(repo,"show",base+":"+READY).stdout)
    # Stage against main, using an isolated index, so no worker checkout is changed.
    with tempfile.TemporaryDirectory() as tmp:
        env=dict(os.environ,GIT_INDEX_FILE=str(Path(tmp)/"index"))
        git(repo,"read-tree",base,env=env)
        changes={}
        def put(path,data):
            blob=git(repo,"hash-object","-w","--stdin",data=data).stdout.decode().strip()
            if path in changes and changes[path]!=blob:raise ValueError("archive path collision "+path)
            changes[path]=blob
        new,existing=add_verified(ready,plan,publication,registered["tested_paths"],delivery/"upstream-files",
                    delivery/"receipt-zips",registered["upstream_base"],commit,put)
        result={"registered_release":commit,"base":base,"branch":branch,"new_files":len(new),"already_filed":existing}
        if not new:return dict(result,status="ALREADY_COVERED")
        before=git(repo,"ls-tree","-r","-z",base,"--",ARCHIVE).stdout
        for line in before.split(b"\0"):
            if not line: continue
            info,path=line.split(b"\t",1);path=path.decode()
            if path in changes and changes[path]!=info.split()[2].decode():
                raise ValueError("archive source slot already occupied "+path)
        put(READY,(json.dumps(ready,ensure_ascii=False,indent=2)+"\n").encode())
        instructions=b"".join(f"100644 {blob}\t{p}\n".encode() for p,blob in sorted(changes.items()))
        git(repo,"update-index","--index-info",env=env,data=instructions)
        tree=git(repo,"write-tree",env=env).stdout.decode().strip()
        known=git(repo,"ls-remote","origin",ref).stdout.decode().split()
        if known:
            head=known[0];git(repo,"fetch","--no-tags","--depth=1","--filter=blob:none","origin",ref)
            old=json.loads(git(repo,"show",head+":"+READY).stdout)
            bindings={r["path"]:(r.get("sha256"),r.get("receipt_sha256")) for r in old["files"]}
            intended=set(new)
            if any(bindings.get(r["path"])!=(r["sha256"],r["receipt_sha256"]) for r in ready["files"] if r["path"] in intended):
                raise ValueError("different covered source/receipt on existing intake branch")
        else:
            head=git(repo,"commit-tree",tree,"-p",base,data=f"Enroll {len(new)} independently checked weighted Vega13 files in the signed publisher\n".encode()).stdout.decode().strip()
            git(repo,"push","--quiet","origin",head+":"+ref,check=False)
            confirmed=git(repo,"ls-remote","origin",ref).stdout.decode().split()
            if not confirmed or confirmed[0]!=head:raise RuntimeError("intake branch was not confirmed")
    body=f"This adds {len(new)} exact Lean sources with their original passing upstream verdicts to the signed submission intake. The complete mathematical tree and native theorem are checked. Every file records its source commit, SHA-256, receipt digest, and original checker run. The existing publisher checks upstream prerequisites, competing filings and its own signed queue before posting.\n\n[Verified W113 release](https://github.com/{REPO}/tree/{commit}/{DEST})\n"
    (delivery/"publisher-intake-PR.md").write_text(body)
    result.update(head=head,compare="https://github.com/"+REPO+"/compare/main..."+branch)
    if not os.getenv("GH_TOKEN") and not os.getenv("W113_PUBLISH_TOKEN"):
        return dict(result,status="INTAKE_BRANCH_READY")
    query=urlencode({"state":"all","base":"main","head":"tharunekam:"+branch})
    def peek():
        res=subprocess.run(["gh","api","repos/"+REPO+"/pulls?"+query],capture_output=True,timeout=90)
        if res.returncode:return None
        blob=json.loads(res.stdout)
        return blob if isinstance(blob,list) else None
    prior=peek()
    if prior==[]:
        try:
            subprocess.run(["gh","pr","create","--repo",REPO,"--base","main","--head",branch,
                    "--title","Enroll the verified pentagon-light weighted Vega13 proof tree",
                    "--body-file",str(delivery/"publisher-intake-PR.md")],capture_output=True,timeout=120)
        except subprocess.TimeoutExpired:pass
        prior=peek()
    if prior:
        return dict(result,status="INTAKE_MERGED" if prior[0].get("merged_at") else "INTAKE_PR_"+prior[0]["state"].upper(),url=prior[0]["html_url"])
    return dict(result,status="INTAKE_BRANCH_READY")

def record_intake(repo,release,result):
    """Record the actual intake outcome on the worker while preserving concurrent research."""
    p=DEST+"/publisher-intake.json"
    blob=git(repo,"hash-object","-w","--stdin",data=(json.dumps(result,indent=2)+"\n").encode()).stdout.decode().strip()
    for _ in range(6):
        git(repo,"fetch","--no-tags","--depth=1","--filter=blob:none","origin","refs/heads/"+WORKER)
        head=git(repo,"rev-parse","FETCH_HEAD").stdout.decode().strip()
        latest=git(repo,"show",head+":"+p,check=False)
        if latest.returncode==0:
            old=json.loads(latest.stdout)
            if old==result or old.get("status")=="INTAKE_MERGED" or (old.get("url") and not result.get("url")):
                return head
        check=git(repo,"rev-parse",head+":"+DEST+"/verified-manifest.json").stdout
        expected=git(repo,"rev-parse",release+":"+DEST+"/verified-manifest.json").stdout
        if check!=expected:raise RuntimeError("registered worker release changed")
        with tempfile.TemporaryDirectory() as tmp:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(tmp)/"index"))
            git(repo,"read-tree",head,env=env)
            git(repo,"update-index","--add","--cacheinfo",f"100644,{blob},{p}",env=env)
            tree=git(repo,"write-tree",env=env).stdout.decode().strip()
            update=git(repo,"commit-tree",tree,"-p",head,data=b"Record the verified Vega13 publisher intake and exact branch\n").stdout.decode().strip()
            if git(repo,"push","--quiet","origin",update+":refs/heads/"+WORKER,check=False).returncode==0:return update
    raise RuntimeError("The intake receipt could not be committed to the worker branch")

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("math_work_checkout");p.add_argument("verified_delivery");p.add_argument("worker_commit")
    a=p.parse_args();print(json.dumps(stage_checkout(a.math_work_checkout,a.verified_delivery,a.worker_commit),indent=2))
