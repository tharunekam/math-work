"""Prepare exact dependent sources and restore the official Windows Lean distribution."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
area = Path(__file__).resolve().parent
inputs = json.loads((area / "inputs.json").read_bytes())
canonical, formal, result = (root / s for s in ("canonical","formal","result"))
result.mkdir(exist_ok=True)

def git(repo,*args):
    return subprocess.check_output(["git","-C",str(repo),*args],text=True).strip()

def digest(p): return sha256(p.read_bytes()).hexdigest()

assert git(canonical,"rev-parse","HEAD")==inputs["base"]
assert git(root/"dependent","rev-parse","HEAD")==inputs["source"]
assert git(canonical,"rev-parse","HEAD:"+inputs["parentPath"])==inputs["parentBlob"]
assert digest(canonical/inputs["parentPath"])==inputs["parentSha256"]
assert git(canonical,"rev-parse","HEAD:tools/check.sh")=="811104a5e4640936c6756b6af84cebb84c13f9bc"
for _,path,expected in inputs["ancestors"]: assert digest(canonical/path)==expected,path
def lint(target):
    raw=subprocess.check_output([sys.executable,"-I","-X","utf8","tools/lint.py",target,"data/catalog.json"],cwd=canonical)
    return raw,json.loads(raw)
_,parent=lint(inputs["parentPath"])
assert parent["ok"] and [sha256(h.encode()).hexdigest() for h in parent["hypotheses"]]==inputs["publishedChildSha256"]
# The signed prerequisite is an ancestor of the reachable fork checkout.
git(canonical,"merge-base","--is-ancestor",inputs["prerequisite"],inputs["base"])
fetch=subprocess.run(["git","-C",str(canonical),"fetch","--depth=1","origin",inputs["clean"]],capture_output=True)
if fetch.returncode==0:
    git(canonical,"checkout","--detach",inputs["clean"])
files=[]
for spec in inputs["candidates"]:
    original=root/"dependent"/spec["original"]
    target=canonical/spec["canonical"]
    assert digest(original)==spec["sha256"] and git(canonical,"hash-object",str(original))==spec["blob"]
    if fetch.returncode!=0:
        target.write_bytes(original.read_bytes())
        git(canonical,"add","--sparse","--",spec["canonical"])
    assert target.read_bytes()==original.read_bytes()
    raw,item=lint(spec["canonical"])
    assert item["ok"] and item["prerequisite"]==inputs["parentPath"]
    assert len(item["hypotheses"])==2 and all("set_option" not in h for h in item["hypotheses"])
    (result/("lint-"+Path(spec["canonical"]).stem+".json")).write_bytes(raw)
    files.append(spec["canonical"])
if fetch.returncode!=0:
    assert git(canonical,"write-tree")==inputs["tree"]
    git(canonical,"-c","user.name=Math Fleet","-c","user.email=math-fleet@users.noreply.github.com",
        "commit","-m","Reconstruct the authenticated 13-certificate E1052 source tree")
assert git(canonical,"rev-parse","HEAD^{tree}")==inputs["tree"]
assert sorted(git(canonical,"diff","--name-only",inputs["prerequisite"],"HEAD").splitlines())==sorted(files)
assert not git(canonical,"status","--porcelain")
record=dict(inputs,checked_commit=git(canonical,"rev-parse","HEAD"),used_immutable_fetch=fetch.returncode==0)
(result/"clean-tree.json").write_text(json.dumps(record,indent=2)+"\n")
print("E1052_EXACT_CLEAN_TREE",json.dumps(record),flush=True)
(result/"paths.txt").write_bytes(("\n".join(files)+"\n").encode())
assert git(formal,"rev-parse","HEAD")==inputs["formal"]
loader=root/"native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
assert git(root/"native-loader","hash-object",str(loader))=="8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
api=runpy.run_path(str(loader));api["TEMP"].mkdir(exist_ok=True);lean=api["toolchain"]()
os.environ["PATH"]=str(lean.parent)+os.pathsep+os.environ["PATH"]
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert inputs["kernel"] in version and "version 4.33.1" in version
with (result/"cache.log").open("ab") as log:
    for attempt in range(3):
        restored=subprocess.run([lean.parent/"lake.exe","exe","cache","get"],cwd=formal,stdout=log,stderr=subprocess.STDOUT)
        if not restored.returncode: break
    restored.check_returncode()
pkgs=json.loads((formal/"lake-manifest.json").read_bytes())["packages"]
pins={p["name"]:p["rev"] for p in pkgs if p["type"]=="git"}
for name,rev in pins.items(): assert git(formal/".lake/packages"/name,"rev-parse","HEAD")==rev
assert pins["mathlib"]==inputs["mathlib"]
(result/"platform.json").write_text(json.dumps({"lean":version,"formal":inputs["formal"],"packages":pins},indent=2)+"\n")
with Path(os.environ["GITHUB_ENV"]).open("a",encoding="utf8") as f: print("E1052_LEAN_BIN="+str(lean.parent),file=f)
