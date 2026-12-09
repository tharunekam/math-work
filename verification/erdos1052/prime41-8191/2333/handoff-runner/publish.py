"""Synchronize the ready-to-file proof and release the unfinished concrete H2 adapter."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys

root=Path.cwd().resolve()
ledger=root/"ledger"
source=root/"source"
prefix="verification/erdos1052/prime41-8191/2333/clean-fork"
hs="research/erdos1052/prime41-tail/forest-valuation-split/native-binding-retry-2333"
branch="swarm/problem-Erdos1052.erdos_1052"
owner="sess-20261208-2333-b855"
proof="research/erdos1052/prime41-8191/repaired-input/"+"Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean"
files=["README.md","native-retry.json","verify_rows.py","pending/Repeated41FactorizationLower.lean","six-row-window.md","six-row-window.json","verify_six_row_window.py","pending/Repeated41SixRowWindow.lean"]
hs_key=" — Canonical repeated-41 prime-factor-list and row-product"
claim_key=" — H1 forced-8191 verification and filing."
def git(*args,check=True):
    return subprocess.run(["git",*args],cwd=ledger,check=check,capture_output=True)
def string(*args):
    return git(*args).stdout.decode().strip()
receipt=json.loads((root/"results/clean-accepted.json").read_bytes())
assert receipt["status"]=="accepted" and receipt["exit"]==0
assert receipt["binding"]["head"]=="8067e130b577cab7f56ec9353ae7bbc1c494ca1a"
prio=json.loads((root/"results/signed-and-fork.json").read_bytes())
repo_src=source/prefix
for attempt in range(4):
    git("fetch","--no-tags","origin",branch)
    git("checkout","-B",branch,"FETCH_HEAD")
    git("pull","--rebase","--no-stat","origin",branch)
    assert string("rev-parse","HEAD:"+proof)==receipt["git_blob"]
    board=ledger/"SWARM_STATE.md"
    lines=board.read_text().splitlines(keepends=True)
    pub=[i for i,s in enumerate(lines) if s.startswith("PUBLISHING("+owner+",") and claim_key in s]
    adapter=[i for i,s in enumerate(lines) if s.startswith("CLAIMED("+owner+",") and hs_key in s]
    dest=ledger/prefix
    dest.mkdir(parents=True,exist_ok=True)
    for file in repo_src.iterdir():
        if file.is_file():shutil.copyfile(file,dest/file.name)
    for file in (root/"results").iterdir():
        if file.is_file():shutil.copyfile(file,dest/file.name)
    git("add","--sparse",prefix)
    if pub:
        if prio.get("pulls_for_submission_branch"):
            tag="SUBMITTED("+owner+")"
            action=" The upstream pull request is "+prio["pulls_for_submission_branch"][0]+"."
        else:
            tag="READY_FOR_PUBLISH"
            action=" GitHub returned 403 to this integration, followed by an empty all-state PR lookup. A CLI-enabled session can claim the [one-file submission and ready PR text]("+prefix+"/READY.md). Publishing ownership is released."
        lines[pub[0]]=tag+claim_key+" Both unmodified stock runs accepted OMA.solution. [Clean receipt]("+prefix+"/clean-accepted.json), [complete environment and verdict archives]("+prefix+"), [first acceptance](verification/erdos1052/prime41-8191/2333/stock-v2-accepted.json)."+action+" Session "+owner+".\n"
    if adapter:
        git("fetch","--no-tags","origin","1e924ecb00736cb2dee4643e978c256323e27b30")
        for name in files:
            path=hs+"/"+name
            out=ledger/path
            out.parent.mkdir(parents=True,exist_ok=True)
            out.write_bytes(git("show","1e924ecb00736cb2dee4643e978c256323e27b30:"+path).stdout)
        git("add","--sparse",hs)
        lines[adapter[0]]="OPEN FOR LEAN FORMALIZATION (released "+owner+") — The [raw-balance derivation]("+hs+"/README.md) supplies the forest hypotheses and gives a ≥ 3642, or a ≥ 3646 with 3 ∤ a. The ten successor rows and [independent six-row window]("+hs+"/six-row-window.md) passed exact arithmetic replay. The concrete Mathlib import stopped before source elaboration. The two reconstructed Lean assemblies await checking. [Native retry receipt]("+hs+"/native-retry.json).\n"
    board.write_text("".join(lines))
    git("add","SWARM_STATE.md")
    if not string("diff","--cached","--name-only"):
        print("Receipt and owned coordination rows are already current.")
        sys.exit(0)
    git("commit","-m","[problem-Erdos1052.erdos_1052]["+owner+"] checkpoint: ready verified 8191 PR and release native H2 adapters | remaining sorrys: 0")
    fresh=git("pull","--rebase","--no-stat","origin",branch,check=False)
    if fresh.returncode:
        git("rebase","--abort",check=False)
        continue
    if git("push","origin","HEAD:refs/heads/"+branch,check=False).returncode:continue
    commit=string("rev-parse","HEAD")
    git("fetch","--no-tags","origin",branch)
    git("merge-base","--is-ancestor",commit,"FETCH_HEAD")
    live=string("show","FETCH_HEAD:SWARM_STATE.md")
    if pub:assert lines[pub[0]].strip() in live
    if adapter:assert lines[adapter[0]].strip() in live
    print("ARCHIVED",commit,"CLEAN_ACCEPTED",True,flush=True)
    sys.exit(0)
raise RuntimeError("Concurrent changes prevented the shared update; the evidence is in the workflow artifact.")
