"""Write the independent evidence without racing a live claimant."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

root=Path.cwd().resolve()
ledger=root/"ledger"
evidence=root/"results"
runner=root/"source"/"verification/erdos1052/prime41-8191/2333/handoff-runner"
options=json.loads((runner/"request.json").read_bytes())
branch="swarm/problem-Erdos1052.erdos_1052"
owner="sess-20261208-2333-b855"
prefix="verification/erdos1052/prime41-8191/2333/clean-fork"
dest=ledger/prefix
def git(*args,check=True):
    return subprocess.run(["git",*args],cwd=ledger,check=check,capture_output=True,text=True)
def status_file(name):
    return json.loads((evidence/name).read_bytes())
run=status_file("clean-state.json")
success=(evidence/"clean-accepted.json").is_file()
priority=status_file("signed-and-fork.json")
unique=not priority.get("exact_descendant_or_new_ancestor_proof") and not priority.get("queue",{}).get("earliest") and not priority.get("changed_inputs") and priority.get("tracked_paths")==33
stamp=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
for n in range(4):
    git("fetch","--no-tags","origin",branch)
    git("checkout","-B",branch,"FETCH_HEAD")
    git("pull","--rebase","--no-stat","origin",branch)
    state=ledger/"SWARM_STATE.md"
    lines=state.read_text().splitlines(keepends=True)
    indexes=[i for i,row in enumerate(lines) if row.startswith("PUBLISHING("+owner+",") and " — H1 forced-8191 verification and filing." in row]
    if len(indexes)!=1:
        print("Another session updated the publishing row. Raw data remains in this workflow artifact.")
        sys.exit(0)
    k=indexes[0]
    dest.mkdir(parents=True,exist_ok=True)
    for item in evidence.iterdir():
        if item.is_file():shutil.copyfile(item,dest/item.name)
    shutil.copyfile(runner/"local-observed.json",dest/"local-observed.json")
    title=" — H1 forced-8191 verification and filing. "
    original="[First stock acceptance](verification/erdos1052/prime41-8191/2333/stock-v2-accepted.json). "
    filing="[One-file fork](https://github.com/tharunekam/open-math-agents/commit/8067e130b577cab7f56ec9353ae7bbc1c494ca1a). "
    audit="[Priority and 33 canonical inputs]("+prefix+"/signed-and-fork.json). "
    failures="[Local parent-build exit 2]("+prefix+"/local-observed.json) preceded candidate elaboration. "
    active="[Exact-fork checker](https://github.com/tharunekam/math-work/actions/runs/48200305969) is "+run["status"]+". "
    accepted="[Independently verified clean acceptance]("+prefix+"/clean-accepted.json), with the full environment and stock archives in the same directory. "
    tag="PUBLISHING("+owner+", "+stamp+")"
    if options.get("release_on_completion"):
        tag="OPEN"
        suffix="Released by "+owner+". Check signed priority, duplicate PRs and the current owner, then file the verified branch on clean acceptance. "
    else:
        suffix=""
    lines[k]=tag+title+original+filing+(accepted if success else active)+failures+audit+suffix+"\n"
    state.write_text("".join(lines))
    git("add","SWARM_STATE.md",prefix)
    msg="[problem-Erdos1052.erdos_1052]["+owner+"] checkpoint: "+("archive exact-fork stock acceptance" if success else "record local parent-build outcome and signed filing priority")+" | remaining sorrys: 0"
    git("commit","-m",msg)
    fresh=git("pull","--rebase","--no-stat","origin",branch,check=False)
    if fresh.returncode:
        git("rebase","--abort",check=False)
        continue
    if git("push","origin","HEAD:refs/heads/"+branch,check=False).returncode:
        continue
    sha=git("rev-parse","HEAD").stdout.strip()
    git("fetch","--no-tags","origin",branch)
    git("merge-base","--is-ancestor",sha,"FETCH_HEAD")
    assert lines[k].strip() in git("show","FETCH_HEAD:SWARM_STATE.md").stdout
    print("ARCHIVED",sha,"CLEAN_ACCEPTED",success,"PRIORITY_CLEAR",unique,flush=True)
    sys.exit(0)
raise RuntimeError("The shared ref moved repeatedly. Artifacts remain available in the workflow.")
