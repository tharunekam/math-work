"""Checkpoint the D112 native packing search beneath group 15 mark 15763/808."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import zlib


REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/w102"
CATALOGUE = "cb1e7c56cc4b9f1ce8d4215dbdbe0b35bd429efa39e1477bee24c036c7360ea1"
INSTANCE = "fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7"
SOLVER = "52400b49e78d2e2eda9c5b03302bf9fa5192f2f9672a996b4b5f1e7d262de210"
BASE = Path(__file__).resolve().parent
LANES = 4
CHOICES = 107
MISSION = "sample-323/D112=1637/mark-15=15763-808/group-17-index-1-through-106"


def encoded(data):
    return (json.dumps(data, sort_keys=True, separators=(",",":"))+"\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(*args, data=None, env=None, check=True):
    return subprocess.run(["git",*args],input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          env=env,check=check)


def prepare(work):
    archive=(BASE.parent/"unpointed-catalogue.json").read_bytes()
    source=(BASE.parent/"resume-native-cover.cpp").read_bytes()
    if digest(archive)!=CATALOGUE or digest(source)!=SOLVER:
        raise ValueError("frozen geometry or solver source changed")
    entry=json.loads(archive)["files"]["full-unpointed.txt"]
    raw=zlib.decompress(base64.b64decode(entry["zlib_base64"],validate=True))
    if entry["sha256"]!=INSTANCE or digest(raw)!=INSTANCE:raise ValueError("wrong native input")
    (work/"instance").write_bytes(raw)
    (work/"solver.cpp").write_bytes(source)
    subprocess.run(["g++","-O3","-std=c++17","-DNATIVE_CATALOGUE_WORDS=164",
                    str(work/"solver.cpp"),"-o",str(work/"solver")],check=True)


def original(lane):
    return [[0,0,b] for b in range(1,CHOICES) if (b-1)%LANES==lane]


def validate(pending,lane):
    roots={tuple(x) for x in original(lane)}
    paths={tuple(x) for x in pending}
    if len(pending)!=len(paths) or any(p[:3] not in roots for p in paths):
        raise ValueError("duplicate prefix or another worker's domain")
    if any(p[:i] in paths for p in paths for i in range(len(p))):
        raise ValueError("overlapping search subtrees")


def solve(work,selected,budget):
    (work/"paths").write_text("".join(" ".join(map(str,p))+"\n" for p in selected))
    output=subprocess.check_output([str(work/"solver"),str(work/"instance"),"0",str(budget),
                                    "--worklist",str(work/"paths")],text=True,timeout=900)
    tasks=[];current=None
    for line in output.splitlines():
        fields=line.split()
        if fields[0]=="task":
            if current is not None:raise ValueError("overlapping solver records")
            current={"prefix":list(map(int,fields[1:])),"pending":[],"marks":[],"splits":[]}
        elif fields[0]=="end_task":
            if not current or "status" not in current:raise ValueError("empty solver result")
            if (current["status"]=="budget")!=bool(current["pending"]):raise ValueError("invalid survivor list")
            if (current["status"]=="witness")!=bool(current["marks"]):raise ValueError("missing positive witness")
            tasks.append(current);current=None
        elif current is None:raise ValueError("data outside a solver record")
        elif fields[0]=="split":current["splits"].append(list(map(int,fields[1:])))
        elif fields[0]=="next_group_index":current["next"]=[int(fields[1]),int(fields[3])]
        elif fields[0]=="status":
            if fields[1] not in ("closed","budget","witness"):raise ValueError("unknown solver conclusion")
            current.update(status=fields[1],nodes=int(fields[3]),dead=int(fields[5]),max_groups=int(fields[7]))
        elif fields[0] in ("pending","mark"):
            target="pending" if fields[0]=="pending" else "marks"
            current[target].append(list(map(int,fields[1:])))
        else:raise ValueError("unexpected solver data")
    if current is not None or [t["prefix"] for t in tasks]!=selected:raise ValueError("incomplete solver batch")
    for t in tasks:
        p=t["prefix"];splits=t["splits"]
        if splits[:2]!=[[12,1,0,105163,2566],[6,97,0,15763,808]] or splits[2][:3]!=[8,107,p[2]]:
            raise ValueError("canonical physical root changed")
        if any(q[:len(p)]!=p for q in t["pending"]):raise ValueError("solver returned an unrelated subtree")
    return tasks


def advance(previous,tasks,lane,run):
    pending={tuple(p) for p in previous["pending"]}
    for task in tasks:
        p=tuple(task["prefix"])
        if p not in pending or task["nodes"]<1:raise ValueError("repeated or empty search task")
        pending.remove(p)
        update={tuple(q) for q in task["pending"]}
        if len(update)!=len(task["pending"]) or pending & update:raise ValueError("duplicate residuals")
        pending.update(update)
    result={"scope":MISSION,"lane":lane,"serial":previous["serial"]+1,"source_sha256":SOLVER,
            "instance_sha256":INSTANCE,"run":run,"previous_state":digest(encoded(previous)),
            "total_nodes":previous["total_nodes"]+sum(t["nodes"] for t in tasks),
            "total_dead":previous["total_dead"]+sum(t["dead"] for t in tasks),
            "pending":sorted(map(list,pending)),"tasks":tasks,
            "positive":previous["positive"]+[t for t in tasks if t["status"]=="witness"]}
    validate(result["pending"],lane)
    return result


def current_head(shallow=True):
    depth=["--depth=1"] if shallow else []
    git("fetch","--quiet","--no-tags",*depth,"origin",f"+refs/heads/{BRANCH}:refs/remotes/origin/w102-native-publish")
    return git("rev-parse","refs/remotes/origin/w102-native-publish").stdout.decode().strip()


def latest(branch_dir,lane,head=None):
    head=head or current_head()
    names=git("ls-tree","-r","--name-only",head,"--",branch_dir).stdout.decode().splitlines()
    if not names:
        empty={"scope":MISSION,"lane":lane,"serial":0,"pending":original(lane),"positive":[],
               "total_nodes":0,"total_dead":0}
        return head,empty
    expected=[f"{branch_dir}/{i:06}.json" for i in range(1,len(names)+1)]
    if sorted(names)!=expected:raise ValueError("noncontiguous lane checkpoint series")
    data=git("show",head+":"+expected[-1]).stdout
    state=json.loads(data)
    if state["lane"]!=lane or state["scope"]!=MISSION or state["serial"]!=len(names) or state["instance_sha256"]!=INSTANCE:
        raise ValueError("invalid lane tip")
    validate(state["pending"],lane)
    return head,state


def publish(branch_dir,lane,previous,current,work):
    raw=encoded(current)
    for attempt in range(10):
        head,live=latest(branch_dir,lane)
        if encoded(live)==raw:return
        if digest(encoded(live))!=current["previous_state"] or live["serial"]!=previous["serial"]:
            raise ValueError("another writer advanced the lane")
        path=f"{branch_dir}/{current['serial']:06}.json"
        blob=git("hash-object","-w","--stdin",data=raw).stdout.decode().strip()
        env=os.environ.copy();env["GIT_INDEX_FILE"]=str(work/"publish-index")
        git("read-tree",head,env=env)
        git("update-index","--add","--cacheinfo",f"100644,{blob},{path}",env=env)
        tree=git("write-tree",env=env).stdout.decode().strip()
        msg=f"mo-460505 W102: native group-15 lane {lane}, {current['total_nodes']} checked nodes and {len(current['pending'])} remaining subtrees\n"
        commit=git("commit-tree",tree,"-p",head,data=msg.encode()).stdout.decode().strip()
        pushed=git("push","origin",f"{commit}:refs/heads/{BRANCH}",check=False)
        if pushed.returncode==0:return
        time.sleep(min(2**attempt,12))
    raise RuntimeError("worker ref did not accept a fast-forward checkpoint")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("lane",type=int,choices=range(LANES))
    args=parser.parse_args();lane=args.lane
    if os.environ.get("GITHUB_REPOSITORY")!=REPOSITORY or os.environ.get("GITHUB_REF")!=f"refs/heads/{BRANCH}":
        raise ValueError("publication is restricted to the W102 worker branch")
    root=Path(git("rev-parse","--show-toplevel").stdout.decode().strip())
    subtree=str(BASE.relative_to(root))
    branch_dir=f"{subtree}/results/lane-{lane}"
    trigger=os.environ["GITHUB_SHA"]
    subject=git("show","-s","--format=%s",trigger).stdout.decode().strip()
    if not subject.startswith("mo-460505 W102 run unpointed group15 "):raise ValueError("wrong request prefix")
    changed=git("diff-tree","--no-commit-id","--name-only","-r",trigger+"^",trigger).stdout.decode().splitlines()
    if len(changed)!=1 or not changed[0].startswith(subtree+"/requests/"):
        raise ValueError("a research request must introduce exactly one dedicated manifest")
    if git("cat-file","-e",trigger+"^:"+changed[0],check=False).returncode==0:
        raise ValueError("request must be a new file")
    manifest=json.loads(git("show",trigger+":"+changed[0]).stdout)
    if manifest["scope"]!=MISSION or manifest["source_sha256"]!=SOLVER or manifest["catalogue_sha256"]!=CATALOGUE:
        raise ValueError("wrong proof input or scope")
    required=manifest["lane_tips"][str(lane)]
    _,previous=latest(branch_dir,lane)
    if previous.get("positive") or not previous["pending"]:
        print("lane already has a witness or a complete exclusion");return
    if previous["serial"]!=required["serial"] or digest(encoded(previous))!=required["state_sha256"]:
        print("stale request; another execution advanced this exact lane");return
    git("config","user.name","W102 native checkpoint");git("config","user.email","41898282+github-actions[bot]@users.noreply.github.com")
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);prepare(work)
        while time.monotonic()-start<4800 and previous["pending"] and not previous["positive"]:
            selected=previous["pending"][:6]
            jobs=solve(work,selected,350000)
            current=advance(previous,jobs,lane,f"{os.environ['GITHUB_RUN_ID']}/{os.environ['GITHUB_RUN_ATTEMPT']}")
            publish(branch_dir,lane,previous,current,work)
            print(lane,current["serial"],current["total_nodes"],len(current["pending"]),flush=True)
            previous=current


if __name__=="__main__":main()
