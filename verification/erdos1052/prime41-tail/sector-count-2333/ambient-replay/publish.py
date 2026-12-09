"""Publish this single claim's raw receipt after a fresh shared-branch rebase."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

root=Path.cwd().resolve()
ledger=root/"ledger"
candidate=root/"source"/"ambient-result"/"receipt.json"
if not candidate.is_file():
    print("No compiler receipt was produced. The workflow log records the setup fault.")
    sys.exit(0)
receipt=json.loads(candidate.read_text())
good=receipt.get("status")=="accepted"
module="Repeated41SectorAmbient"
if good:
    ck=receipt["modules"][module]["checks"]
    assert len(ck)==2 and all(c["exit"]==0 for c in ck)
branch="swarm/problem-Erdos1052.erdos_1052"
owner="sess-20261208-2333-b855"
prefix="verification/erdos1052/prime41-tail/sector-count-2333"
where=ledger/prefix
def git(*args,check=True):
    return subprocess.run(["git",*args],cwd=ledger,check=check,text=True,capture_output=True)
def gh_run():
    import os
    return os.environ["GITHUB_SERVER_URL"]+"/"+os.environ["GITHUB_REPOSITORY"]+"/actions/runs/"+os.environ["GITHUB_RUN_ID"]
for attempt in range(4):
    git("fetch","--no-tags","origin",branch)
    git("checkout","-B",branch,"FETCH_HEAD")
    git("pull","--rebase","--no-stat","origin",branch)
    state=ledger/"SWARM_STATE.md"
    lines=state.read_text().splitlines(keepends=True)
    needle=" — Joint ambient Euler bound for the constructed repeated-41"
    owned=[n for n,v in enumerate(lines) if v.startswith("CLAIMED("+owner+",") and needle in v]
    if len(owned)!=1:
        print("Specific claim was already updated, released or transferred. Preserving its current state.")
        sys.exit(0)
    k=owned[0]
    if good:
        rows=receipt["modules"][module]
        target=ledger/"lemmas"/(module+".lean")
        data=root/"source"/"verification/erdos1052/prime41-tail/sector-count-2333/ambient-replay"/(module+".lean")
        assert git("hash-object",str(data)).stdout.strip()==rows["blob"]
        shutil.copyfile(data,target)
        git("add",str(target))
        lines[k]="PROVED("+owner+") — [Joint ambient Euler bound](lemmas/Repeated41SectorAmbient.lean) from unitary perfection for the forced ten primes and the disjoint unanchored supports of the physical labels. The residual ratio is strictly below 18129/18128. [Compiler and kernel receipt]("+prefix+"/ambient-verdict.json). Registered H2 uniform upper bound remains OPEN.\n"
    else:
        lines[k]="OPEN — Joint ambient Euler bound for the constructed repeated-41 unanchored supports. Released by "+owner+" following the [native replay]("+gh_run()+"). [Compiler diagnostics]("+prefix+"/ambient-verdict.json). The verified per-sector Euler identities and counts remain available.\n"
    where.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(candidate,where/"ambient-verdict.json")
    state.write_text("".join(lines))
    git("add","SWARM_STATE.md",prefix+"/ambient-verdict.json")
    message=("[problem-Erdos1052.erdos_1052]["+owner+"] "+("proved: joint ambient sector Euler ratio" if good else "checkpoint: exact compiler diagnostic for sector Euler ratio")+" | remaining sorrys: 0")
    git("commit","-m",message)
    fresh=git("pull","--rebase","--no-stat","origin",branch,check=False)
    if fresh.returncode:
        git("rebase","--abort",check=False)
        continue
    pushed=git("push","origin","HEAD:refs/heads/"+branch,check=False)
    if pushed.returncode:
        continue
    committed=git("rev-parse","HEAD").stdout.strip()
    git("fetch","--no-tags","origin",branch)
    git("merge-base","--is-ancestor",committed,"FETCH_HEAD")
    board=git("show","FETCH_HEAD:SWARM_STATE.md").stdout
    assert lines[k].strip() in board
    print("Verified shared-branch commit",committed,flush=True)
    sys.exit(0)
raise RuntimeError("Concurrent edits prevented publication. The raw receipt is archived with the run.")
