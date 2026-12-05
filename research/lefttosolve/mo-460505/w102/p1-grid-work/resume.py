from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

LANE = "research/lefttosolve/mo-460505/w102"
POINT = LANE + "/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39"
QUEUE = LANE + "/p1-grid-work"
OUT = QUEUE + "/checkpoints/r21-102"
BRANCH = "research/math-fleet/w102"
SOURCE = "d6fdadf8ed5e63af40f046b145c75fbccbfff285"
FIRST = POINT + "/signed-grid-21-102-refined-15.json"
FIRST_SHA = "c844769385f5d04618bbceaba3ab5fcda79fe445a863733dfc8c2ca32465221c"
PROVENANCE = {"sample":323, "seed":21, "signed_total":102, "grid_direction":1387,
              "grid_sha256":"196b70693a42657984f54a7bf1966562ef669dc146a2907ecc07d832b6ced8f5",
              "domain_sha256":"9534ed295745eb60d0fe87091dcd5140280684a9eced2757e1879af4db3b4d6b",
              "bank_sha256":"c7e9dff9fb1bad1b907a8c53a96106228c38f10fec616e89529653a6e6e54e72"}

def git(folder, *args, check=True):
    return subprocess.run(["git","-C",str(folder),*args], check=check, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def require(test, message):
    if not test:
        raise RuntimeError(message)

def fresh(pub):
    git(pub,"fetch","--no-tags","--depth=1","origin","refs/heads/"+BRANCH)
    git(pub,"reset","--hard","FETCH_HEAD")

def existing(pub, path):
    probe = git(pub,"show","HEAD:"+path,check=False)
    if probe.returncode == 0:
        return probe.stdout
    if b"does not exist" not in probe.stderr and b"exists on disk" not in probe.stderr:
        raise RuntimeError(probe.stderr.decode(errors="replace"))
    return None

def validate(raw):
    value=json.loads(raw)
    require(value["provenance"] == PROVENANCE, "Different scientific work item")
    require(isinstance(value["pending"],list) and isinstance(value["nodes"],list),"Malformed checkpoint")
    return value

def publish(pub,path,raw,number,left):
    for attempt in range(8):
        fresh(pub)
        previous=existing(pub,path)
        if previous is not None:
            require(previous == raw, "Conflicting immutable successor")
            return
        target = pub/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(raw)
        git(pub,"add","--sparse","--",path)
        git(pub,"-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit","-m",f"MO-460505 W102 check {number} mandatory branches of R21 grid 102, {left} prefixes remain")
        push=git(pub,"push","origin","HEAD:refs/heads/"+BRANCH,check=False)
        if push.returncode == 0:
            return
    fresh(pub)
    require(existing(pub,path)==raw, "W102 branch moved repeatedly without accepting the immutable checkpoint")

def main():
    require(os.environ["GITHUB_REPOSITORY"]=="tharunekam/math-work" and
            os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH, "Wrong repository or branch")
    work=Path(os.environ["GITHUB_WORKSPACE"])
    pub=work/"control"; frozen=work/"frozen"
    require(git(frozen,"rev-parse","HEAD").stdout.decode().strip()==SOURCE,"Incorrect immutable scientific base")
    paths=git(pub,"diff-tree","--no-commit-id","--name-only","--diff-filter=A","-r","HEAD").stdout.decode().splitlines()
    paths=[p for p in paths if p.startswith(QUEUE+"/requests/") and p.endswith(".json")]
    require(len(paths)==1,"Expected a single new science request")
    manifest=json.loads((pub/paths[0]).read_bytes())
    first=manifest["previous_path"]
    sha=manifest["previous_sha256"]
    require(manifest["source_commit"]==SOURCE and manifest["case"]=="R21-D1387-102","Wrong source or case")
    require(re.fullmatch("[0-9a-f]{64}",sha) and Path(paths[0]).stem==sha, "Unexpected request identity")
    require(first==FIRST and sha==FIRST_SHA or re.fullmatch(re.escape(OUT)+"/[0-9a-f]{64}\\.json",first),"Invalid prior path")
    require(type(manifest["waves"]) is int and 1<=manifest["waves"]<=32,"Invalid bounded wave count")
    fresh(pub)
    raw=(frozen/FIRST).read_bytes() if first==FIRST else existing(pub,first)
    require(raw is not None and digest(raw)==sha, "Missing or stale requested checkpoint")
    previous=validate(raw)
    if not previous["pending"] or existing(pub,OUT+"/"+sha+".json") is not None:
        print("The requested checkpoint is exhausted or already advanced.")
        return
    with tempfile.TemporaryDirectory() as scratch:
        tmp=Path(scratch)
        for i in range(manifest["waves"]):
            if not previous["pending"]:
                break
            (tmp/"prior.json").write_bytes(raw)
            name=OUT+"/"+sha+".json"
            fresh(pub)
            nxt=existing(pub,name)
            if nxt is None:
                args=["node",POINT+"/aperiodic-signed-plane-refined-frontier.mjs",
                     POINT+"/point-domain-21.json",POINT+"/hull-21-completed-grid-trials.json","102",
                     POINT+"/ambient-frontier-bank-manifest.json",str(tmp/"prior.json"),"256",
                     str(tmp/"next.json"),POINT+"/aperiodic-grid-21-single-points.json"]
                subprocess.run(args,cwd=frozen,check=True,timeout=480)
                nxt=(tmp/"next.json").read_bytes()
                new=validate(nxt)
                require(new["initial_pending"]==previous["pending"] and 1<=len(new["nodes"])<=256,
                        "Broken or empty frontier transition")
                publish(pub,name,nxt,len(new["nodes"]),len(new["pending"]))
            else:
                new=validate(nxt)
                require(new["initial_pending"]==previous["pending"],"Broken checkpoint ancestry")
            raw=nxt;sha=digest(nxt);previous=new
            print(json.dumps({"file":name,"sha256":sha,"nodes":len(new["nodes"]),"remaining":len(new["pending"])}),flush=True)

if __name__=="__main__":
    main()
