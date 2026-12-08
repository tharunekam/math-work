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

assert git(canonical,"rev-parse","HEAD")==inputs["canonical"]
assert git(canonical,"rev-parse","HEAD^")==inputs["root"]
assert git(canonical,"diff","--name-status","HEAD^","HEAD")=="A\t"+inputs["parentPath"]
assert git(canonical,"rev-parse","HEAD:"+inputs["parentPath"])==inputs["parentBlob"]
assert digest(canonical/inputs["parentPath"])==inputs["parentSha256"]
assert git(canonical,"rev-parse","HEAD:tools/check.sh")=="811104a5e4640936c6756b6af84cebb84c13f9bc"
for _,path,h in inputs["ancestors"]: assert digest(canonical/path)==h, path
assert git(root/"dependent","rev-parse","HEAD")==inputs["source"]
parent_lint=json.loads(subprocess.check_output([sys.executable,"-I","-X","utf8","tools/lint.py",inputs["parentPath"],"data/catalog.json"],cwd=canonical))
assert [sha256(h.encode()).hexdigest() for h in parent_lint["hypotheses"]]==inputs["publishedChildSha256"]
files=[]
for source,target,h in inputs["candidates"]:
    data=(root/"dependent"/source).read_bytes()
    assert git(root/"dependent","rev-parse","HEAD:"+source)==inputs["candidateGitBlobs"][Path(source).name]
    assert sha256(data).hexdigest()==h and not git(canonical,"ls-tree","HEAD","--",target)
    (canonical/target).write_bytes(data)
    lint=subprocess.check_output([sys.executable,"-I","-X","utf8","tools/lint.py",target,"data/catalog.json"],cwd=canonical)
    verdict=json.loads(lint);assert verdict["ok"] and verdict["prerequisite"]==inputs["parentPath"]
    assert len(verdict["hypotheses"])==2 and all("set_option" not in h for h in verdict["hypotheses"])
    (result/("lint-"+Path(target).stem+".json")).write_bytes(lint)
    git(canonical,"add","--sparse","--",target);files.append(target)
git(canonical,"-c","user.name=Math Fleet","-c","user.email=math-fleet@users.noreply.github.com","commit","-m","E1052: check both exact child rank reductions")
assert sorted(git(canonical,"diff","--name-only",inputs["canonical"],"HEAD").splitlines())==sorted(files)
assert not git(canonical,"status","--porcelain")
(result/"clean-tree.json").write_text(json.dumps(dict(inputs,child_tree=git(canonical,"rev-parse","HEAD^{tree}"),commit=git(canonical,"rev-parse","HEAD")),indent=2)+"\n")
print("E1052_VERIFIED_CLEAN_CHILD_TREE "+json.dumps({"parent":inputs["canonical"],"child_tree":git(canonical,"rev-parse","HEAD^{tree}"),"reductions_tree":git(canonical,"rev-parse","HEAD:reductions"),"clean_diff":git(canonical,"diff","--name-status",inputs["canonical"],"HEAD"),"blobs":inputs["candidateGitBlobs"]}),flush=True)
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
