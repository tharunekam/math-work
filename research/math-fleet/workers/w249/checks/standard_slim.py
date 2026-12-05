"""Isolate the ordinary forward and backward rank recursions from the HC scan."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
work = root / "work"
ml = root / "mathlib"
lemmas = work / "research/math-fleet/workers/w249/lemmas"
statement = "OMAStatements.S_mo_270482"
parents = {statement: [], "HookModel": [statement], "HookContent": ["HookModel"],
           "HookContentSlides": ["HookContent"], "HookContentAlgorithm": ["HookContentSlides"],
           "StandardSlide": [], "StandardMoves": ["HookContentSlides","StandardSlide"],
           "StandardPaths": ["HookContentAlgorithm","StandardMoves"], "StandardBackPaths": ["StandardPaths"]}
for name in ("StandardPaths","StandardBackPaths"):
    (ml/(name+".lean")).write_bytes((lemmas/(name+".lean")).read_bytes())
audit={"StandardPaths":"TableauFleet.npsForwardWalk_bands","StandardBackPaths":"TableauFleet.npsUndoPath_bands"}
status,logs,axioms={}, {}, {}
def check(args):
    result=subprocess.run(["lake","env","lean","-j1",*args],cwd=ml,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
    print("$ lake env lean -j1 "+" ".join(args)+"\n"+result.stdout,flush=True)
    return {"command":["lake","env","lean","-j1",*args],"exit_code":result.returncode,"stdout":result.stdout}
for module,needs in parents.items():
    if any(status.get(n) not in {"pass","warning"} for n in needs):
        status[module]="blocked"
        continue
    base=module.replace(".","/")
    artifact=".lake/build/lib/lean/"+base+".olean"
    (ml/artifact).parent.mkdir(parents=True,exist_ok=True)
    record=check(["-o",artifact,base+".lean"])
    logs[module]=record
    status[module]="failed" if record["exit_code"] or "error:" in record["stdout"] else ("warning" if module!=statement and "warning:" in record["stdout"] else "pass")
    if module in audit and status[module] in {"pass","warning"}:
        name=audit[module]
        (ml/"OrdinaryAudit.lean").write_text("import "+module+"\n#print axioms "+name+"\n")
        result=check(["OrdinaryAudit.lean"])
        axioms[name]=result
        allowed={"propext","Classical.choice","Quot.sound"}
        hit=re.search(re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",result["stdout"])
        if result["exit_code"] or not (hit and set(hit[1].split(", ")) <= allowed or "'"+name+"' does not depend on any axioms" in result["stdout"]):
            status[module]="failed audit"
def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()
originals={name:hashlib.sha256((lemmas/(name+".lean")).read_bytes()).hexdigest() for name in parents if name!=statement}
receipt={"run":os.environ["GITHUB_RUN_ID"],"worker_revision":git(work,"rev-parse","HEAD"),"mathlib":git(ml,"rev-parse","HEAD"),
         "kernel":subprocess.check_output(["lake","env","lean","--version"],cwd=ml,text=True).strip(),
         "scope":"ordinary rank forward/backward recursion and its seven dependencies",
         "original_sha256":originals,"changed_headers_only":[statement,"StandardSlide"],
         "replacement_imports":(ml/"selective-modules.txt").read_text().splitlines(),
         "status":status,"logs":logs,"axioms":axioms}
(root/"receipts").mkdir(exist_ok=True)
(root/"receipts/receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("ORDINARY_SUMMARY",json.dumps(status),flush=True)
sys.exit(0 if all(v=="pass" for v in status.values()) else 1)
