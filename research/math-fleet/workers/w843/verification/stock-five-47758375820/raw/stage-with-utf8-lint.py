"""Stage the five analytical files and lint the original clean Git tree."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

source, canonical, output = (Path(arg).resolve() for arg in sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)
manifest = json.loads((source / "manifest.json").read_bytes())
files = manifest["sha256_utf8_files"]

def git(*args):
    return subprocess.check_output(["git", "-C", str(canonical), *args], text=True).strip()

base = git("rev-parse","HEAD")
assert base == manifest["base"]
for name, field in [
    ("tools/check.sh","canonical_checker"),
    ("tools/lint.py","canonical_linter"),
    ("reductions/Erdos687.erdos_687.parts.iii.R3.lean","canonical_grandparent"),
    ("reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.lean","canonical_parent"),
]:
    assert git("rev-parse", base+":"+name) == manifest[field]
subprocess.run(["git","-C",str(canonical),"diff","--exit-code"],check=True)
paths = []
for name, entry in files.items():
    path = entry["path"]
    member = subprocess.run(["git","-C",str(canonical),"cat-file","-e",base+":"+path], capture_output=True)
    if member.returncode != 128:
        raise ValueError("original tree has an unexpected entry: "+path)
    raw = (source / (name+".lean")).read_bytes()
    assert len(raw) == entry["bytes"] <= 512*1024 and sha256(raw).hexdigest() == entry["sha256"]
    target = canonical/path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    paths.append(path)
git("add","--sparse","--",*paths)
env = dict(os.environ)
env.update({key:value for role in ("AUTHOR","COMMITTER") for key,value in [
    ("GIT_"+role+"_NAME","Math Fleet"),
    ("GIT_"+role+"_EMAIL","math-fleet@users.noreply.github.com"),
    ("GIT_"+role+"_DATE","2026-12-06T15:50:00Z")
]})
subprocess.run(["git","-C",str(canonical),"commit","--quiet","-m","Prove the five-eighths prime-gap reduction from four analytic estimates"],env=env,check=True)
changes = git("diff","--name-only",base,"HEAD").splitlines()
assert sorted(changes) == sorted(paths) and not git("status","--porcelain")
tree = {"commit":git("rev-parse","HEAD"),"base":base,"tree":git("rev-parse","HEAD^{tree}"),"files":{}}
for name, entry in files.items():
    path = entry["path"]
    result = subprocess.run([sys.executable,"-X","utf8","-I","tools/lint.py",path,"data/catalog.json"],cwd=canonical,capture_output=True)
    (output/(name+"-lint.json")).write_bytes(result.stdout)
    (output/(name+"-lint.stderr")).write_bytes(result.stderr)
    verdict = json.loads(result.stdout)
    tree["files"][name] = dict(entry,git_blob=git("rev-parse","HEAD:"+path),lint=verdict)
    print(name,entry["bytes"],verdict.get("ok"),verdict.get("errors"),flush=True)
(output/"clean-tree.json").write_text(json.dumps(tree,indent=2)+"\n")
if not all(row["lint"].get("ok") for row in tree["files"].values()): raise SystemExit(1)
