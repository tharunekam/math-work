"""Run one fixed shard of 58 W102 aperiodic-plane ancestor checks."""
from pathlib import Path
import base64
import hashlib
import json
import os
import subprocess
import sys
import time
import zlib

BRANCH = "research/math-fleet/w102"
REPOSITORY = "tharunekam/math-work"
PIN = "0cd4d8aa1d0fce0d12eb929ec92547805e3d0a6f"
ROSTER = "cc43099a02809cfbcfa97ad3284e7c36ad92b00c"
SOURCE = "0f956ac2eb09b6a771f8f177506904f059480d6c"
CAP = Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap")
REL = CAP / "native-27-10-P1-aperiodic/residual-68"
CLI = REL / "screen-marked-ancestor.mjs"
REQUEST = REL / "requests/launch-58.json"
LANES = 4
SUCCESS_KINDS = {"bounded projection", "physical contradiction", "mandatory marked contradiction",
                 "conditional incidence conflict pending independent replay"}

INPUTS = [
    "native-short-equivalences-and-1996.json", "native-1553-marked-physical/complete-third-partition.json",
    "native-1553-marked-physical/verify-coordinate-28-point.mjs", "rebuild-scoped-native-tables.mjs",
    "positive-native-packing/1812-forward/verify-native-capacity-steps.mjs",
    "native-27-10-signed-24302-root-domain.json", "absolute-signed-635483-native-rechecked.json",
    "native-27-10-single-line-horn-16-axis-audit.json",
    *(f"native-27-10-physical-931/shard-{i}.json" for i in (0,1000,2000,3000)),
    *("native-27-10-P1-aperiodic/" + name for name in (
        "physical-propagation.json", "full-signed-native-projection.json", "after-1462-and-1414.json",
        "verify-and-project.mjs", "secondary-four/marked-pair-domains.mjs",
        "secondary-four/saturate-nonvector-fragments.mjs", "residual-68/roster.json",
        "residual-68/project-complete-native-ancestor.mjs", "residual-68/marked-ancestor.mjs",
        "residual-68/screen-marked-ancestor.mjs")),
]

def git(*args, data=None, env=None):
    return subprocess.run(["git", *map(str,args)],input=data,stdout=subprocess.PIPE,
                          check=True,env=env).stdout

def branch_head():
    git("fetch","--quiet","--no-tags","--depth=1","origin","refs/heads/"+BRANCH)
    return git("rev-parse","FETCH_HEAD").decode().strip()

def contents(head,path):
    if not git("ls-tree",head,"--",str(path)).strip():
        return None
    return git("show",head+":"+str(path))

def validate(raw,case):
    result=json.loads(raw)
    if (result.get("scope") != [[27,10],[19,case]] or result.get("source") != SOURCE
            or result.get("roster") != ROSTER or result.get("kind") not in SUCCESS_KINDS):
        raise ValueError(f"Unrecognized ancestor receipt for {case}")
    if result["kind"] == "bounded projection":
        if len(result.get("remaining",[]))!=36 or len(result.get("positive_sha256",""))!=64:
            raise ValueError(f"Incomplete projection for {case}")
    return result

def prior_exhaustion(head,case):
    path=CAP/"hosted-76/results"/f"secondary-{case}-result.json"
    raw=contents(head,path)
    if raw is None:
        return False
    wrap=json.loads(raw)
    data=zlib.decompress(base64.b64decode(wrap["json_zlib_base64"],validate=True))
    if hashlib.sha256(data).hexdigest()!=wrap["raw_sha256"]:
        raise ValueError("Corrupt earlier native proof")
    x=json.loads(data)
    return x.get("exhausted") is True and x.get("condition")==[[27,10],[19,case]] and x.get("signed_secondary")==case and len(x.get("source",""))==40

def save(case,raw,allowed,scratch):
    if case not in allowed:
        raise ValueError("Unreserved case")
    validate(raw,case)
    path=REL/f"secondary-{case}.json"
    env=os.environ.copy()
    env.update(GIT_INDEX_FILE=str(scratch/"publish.index"),GIT_AUTHOR_NAME="W102 research",
               GIT_COMMITTER_NAME="W102 research",GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com",
               GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com")
    blob=git("hash-object","-w","--stdin",data=raw).decode().strip()
    for attempt in range(12):
        head=branch_head()
        old=contents(head,path)
        if old is not None:
            if validate(old,case)!=validate(raw,case):
                raise ValueError(f"Different immutable receipt already exists for {case}")
            return
        git("read-tree",head,env=env)
        git("update-index","--add","--cacheinfo",f"100644,{blob},{path}",env=env)
        tree=git("write-tree",env=env).decode().strip()
        only=git("diff-tree","--no-commit-id","--name-only","-r",head,tree).decode().splitlines()
        if only != [str(path)]:
            raise ValueError(f"Unexpected staged paths {only}")
        message=f"MO-460505 W102 complete marked native ancestor 19#{case}\n".encode()
        commit=git("commit-tree",tree,"-p",head,data=message,env=env).decode().strip()
        push=subprocess.run(["git","push","--porcelain","origin",commit+":refs/heads/"+BRANCH],
                            stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if push.returncode==0:
            print(json.dumps({"case":case,"checkpoint":commit,"path":str(path)}),flush=True)
            return
        if not any(token in push.stdout.lower() for token in (
                "non-fast-forward","fetch first","cannot lock ref","failed to update ref","502","504","timed out","timeout")):
            raise RuntimeError(push.stdout[-1800:])
        time.sleep(min(18,attempt+2))
    raise RuntimeError("Non-force checkpoint retries exhausted")

def main(lane,scratch):
    if os.environ.get("GITHUB_REPOSITORY")!=REPOSITORY or os.environ.get("GITHUB_REF")!="refs/heads/"+BRANCH:
        raise ValueError("Repository or branch does not match W102")
    if lane not in range(LANES):
        raise ValueError("Invalid lane")
    trigger=os.environ["GITHUB_SHA"]
    if git("diff","--name-only","--diff-filter=A",trigger+"^",trigger,"--",REL/"requests").decode().splitlines()!=[str(REQUEST)]:
        raise ValueError("Expected exactly the new 58-case request")
    req=json.loads(git("show",trigger+":"+str(REQUEST)))
    if req.get("source_commit")!=PIN or req.get("roster")!=ROSTER or req.get("format")!=1:
        raise ValueError("Unrecognized source pins")
    bound={"driver":REL/"hosted-run.py","workflow":Path(".github/workflows/w102-marked-native-ancestors.yml")}
    if any(hashlib.sha256(git("show",trigger+":"+str(path))).hexdigest()!=req.get("sha256",{}).get(key)
           for key,path in bound.items()):
        raise ValueError("The manifest and the checked-out control files do not agree")
    git("fetch","--quiet","--no-tags","--depth=1","origin",PIN)
    manifest=json.loads(git("show",PIN+":"+str(REL/"roster.json")))
    all_ids=manifest["new_complete_marked_membership_screen_order"]
    if len(set(all_ids))!=66 or req.get("ids")!=all_ids[8:] or req.get("reserved_v8_ids")!=all_ids[:8]:
        raise ValueError("Manifest does not partition the exact pinned workload")
    shadow=scratch/"pinned"
    for item in INPUTS:
        target=CAP/item
        destination=shadow/target
        destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_bytes(git("show",PIN+":"+str(target)))
    assigned=req["ids"][lane::LANES]
    output=scratch/"outputs"
    deadline=time.monotonic()+43*60
    failures=[]
    for case in assigned:
        if time.monotonic()>deadline:
            raise TimeoutError("Runtime limit; rerun this failed lane to resume immutable checkpoints")
        head=branch_head()
        old=contents(head,REL/f"secondary-{case}.json")
        if old is not None:
            validate(old,case)
            continue
        if prior_exhaustion(head,case):
            print(f"Ancestor {case} already has a complete, independently recorded obstruction",flush=True)
            continue
        try:
            subprocess.run(["node","--max-old-space-size=900",str(shadow/CLI),str(case),str(output)],check=True,
                           timeout=min(360,max(90,int(deadline-time.monotonic()))))
            save(case,(output/f"secondary-{case}.json").read_bytes(),assigned,scratch)
        except (subprocess.SubprocessError,TimeoutError,ValueError,RuntimeError) as exc:
            failures.append((case,str(exc)))
            print(json.dumps({"case":case,"error":str(exc)}),flush=True)
    if failures:
        raise RuntimeError(f"Unfinished scoped cases {failures}")
    print(json.dumps({"lane":lane,"completed_or_previously_checked":assigned}),flush=True)

if __name__=="__main__":
    scratch=Path(sys.argv[2]).resolve()
    scratch.mkdir(parents=True,exist_ok=True)
    main(int(sys.argv[1]),scratch)
