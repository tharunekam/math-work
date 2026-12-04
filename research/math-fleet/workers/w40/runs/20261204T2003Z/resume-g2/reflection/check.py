"""Rebuild the reflected 106-leaf theorem and retain each kernel command, hash, and output."""
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for key in ("tree","lean","checked_modules","build"):p.add_argument(key,type=Path)
a=p.parse_args()
build=a.build.resolve()
build.mkdir(parents=True,exist_ok=True)
def digest(path):return sha256(path.read_bytes()).hexdigest()
subprocess.run([sys.executable,str(here/"make_cover.py"),str(a.tree),str(here/"selected.json"),str(build)],check=True)
shutil.copyfile(here/"Reflection.lean",build/"Reflection.lean")
env=os.environ.copy()
env["LEAN_PATH"]=os.pathsep.join([str(build),str(a.checked_modules.resolve()),env.get("LEAN_PATH","")])
records=[]
for name in ("Reflection", "MirrorCover", "MirrorRoot"):
    command=[str(a.lean.resolve()),"-j1","-DElab.async=false","-s","131072","-o",name+".olean",name+".lean"]
    start=time.monotonic()
    result=subprocess.run(command,cwd=build,env=env,text=True,capture_output=True)
    if result.returncode or "warning:" in result.stdout or result.stderr or "sorryAx" in result.stdout:
        sys.exit(f"Lean exit {result.returncode}\n{result.stdout}\n{result.stderr}")
    records.append({"module":name,"command":command,"elapsed_seconds":round(time.monotonic()-start,3),
        "exit":result.returncode,"stdout":result.stdout,"stderr":result.stderr,"source_sha256":digest(build/(name+".lean")),"olean_sha256":digest(build/(name+".olean"))})
if "'W40MirrorRoot.outcome' depends on axioms: [propext, Classical.choice, Quot.sound]" not in records[-1]["stdout"]:
    raise RuntimeError("Unexpected final axiom audit")
selection=json.loads((here/"selected.json").read_bytes())
summary={"scope":"Unconditional geometric conclusion on the sixteen-point coloring statement using only 106 original case implications, with 44 omitted by reflection.","lean":subprocess.check_output([a.lean,"--version"],text=True).strip(),
    "tree_sha256":digest(a.tree),"selection_sha256":digest(here/"selected.json"),"records":records,
    "original_leaf_source_sha256":{n:digest(a.checked_modules/("W40Leaf"+n+".lean")) for n in selection["kept"]}}
(here/"receipt.json").write_text(json.dumps(summary,indent=2)+"\n")
for name in ("MirrorCover.lean","MirrorRoot.lean"):shutil.copyfile(build/name,here/name)
print(json.dumps(records))
