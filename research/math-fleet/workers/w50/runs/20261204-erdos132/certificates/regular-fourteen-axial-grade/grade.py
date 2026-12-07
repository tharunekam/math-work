"""Replay the immutable finite color certificates directly with stock Lean."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

repo = Path(os.environ["GITHUB_WORKSPACE"]) / "evidence"
packet = Path(__file__).resolve().parent
manifest = json.loads((packet / "manifest.json").read_text(encoding="utf-8"))
source_dir = repo / manifest["sourceRoot"]
out = Path(os.environ["GITHUB_WORKSPACE"]) / "axial-color-kernel"
out.mkdir(exist_ok=True)
subprocess.run(["node", str(source_dir / "generate-axial-pages.mjs"), str(out)], check=True)
shutil.copyfile(source_dir / "AxialPaletteCore.lean", out / "AxialPaletteCore.lean")
env = dict(os.environ)
env["LEAN_PATH"] = str(out)
version = subprocess.check_output(["lean","--version"],text=True).strip()
if manifest["leanCommit"][:12] not in version:
    raise RuntimeError(("unexpected stock Lean version",version))
receipts=[]
for mod in manifest["modules"]:
    name = mod["name"]
    path = out / (name + ".lean")
    if "path" in mod:
        shutil.copyfile(repo / mod["path"], path)
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != mod["sha256"]:
        raise ValueError((name,"immutable source hash mismatch",digest))
    command=["lean","-j1","-o",name+".olean",name+".lean"]
    child=subprocess.run(command,cwd=out,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,check=False)
    stdout=child.stdout.decode("utf-8",errors="replace")
    print(name,child.returncode,flush=True)
    print(stdout,end="",flush=True)
    (out/(name+".log")).write_bytes(child.stdout)
    signatures={}
    for thm in mod["checks"]:
        special=re.search(r"'"+re.escape(thm)+r"' depends on axioms:\s*\[([^\]]*)\]",stdout)
        if special:
            signatures[thm]=[s.strip() for s in special[1].split(",") if s.strip()]
        elif "'"+thm+"' does not depend on any axioms" in stdout:
            signatures[thm]=[]
    passed=(child.returncode==0 and set(signatures)==set(mod["checks"]) and
            all(set(v)<={"propext","Quot.sound","Classical.choice"} for v in signatures.values()))
    result=dict(module=name,source_sha256=digest,source_commit=os.environ["GITHUB_SHA"],
                command=command,returncode=child.returncode,stdout_sha256=hashlib.sha256(child.stdout).hexdigest(),
                lean=version,run=os.environ["GITHUB_RUN_ID"],axioms=signatures,passed=passed)
    receipts.append(result)
    (out/(name+".json")).write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    (out/"verdict.json").write_text(json.dumps(receipts,indent=2)+"\n",encoding="utf-8")
    if not passed and name=="AxialPaletteCore":
        break
passed=all(r["passed"] for r in receipts) and len(receipts)==len(manifest["modules"])
print("Stock axial graph kernel complete:",passed,manifest["totals"])
sys.exit(0 if passed else 1)
