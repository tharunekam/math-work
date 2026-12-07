import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

base = Path.cwd()
packet = base / "evidence" / os.environ["PKT"]
out = base / "equality-check"
out.mkdir(exist_ok=True)
rows = json.loads((packet / "inputs.json").read_text())
shutil.copyfile(packet / "inputs.json", out / "inputs.json")
env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
allowed = {"propext", "Classical.choice", "Quot.sound"}
passed = set()
receipts = []
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "4.33.1" in version, version
stores = []
for dirname in ["previous", "primary"]:
    root = base / dirname
    f = root / "receipts.json"
    if f.exists():
        stores.append((root, {r["name"]:r for r in json.loads(f.read_text())}))

def audited(axioms, targets):
    return (all(set(v) <= allowed for v in axioms.values()) and
            all(any(k.rsplit(".",1)[-1] == n for k in axioms) for n in targets))

for row in rows:
    name = row["name"]
    rec = {"name":name, "sha256":row["sha256"], "commit":row["commit"], "lean_version":version}
    receipts.append(rec)
    miss = [m for m in row["imports"] if m.split(".")[0] not in {"Mathlib","Init","Std"} and m not in passed]
    if miss:
        rec["blocked_by"] = miss
        continue
    for root, index in stores:
        candidate = index.get(name, {})
        code = root / (name+".lean")
        obj = root / (name+".olean")
        log = root / (name+".log")
        if (candidate.get("sha256") == row["sha256"] and candidate.get("lean_version") == version and
            candidate.get("exit_code") == 0 and audited(candidate.get("axioms",{}),row["audit"]) and
            code.exists() and obj.exists() and log.exists() and hashlib.sha256(code.read_bytes()).hexdigest()==row["sha256"]):
            for f in [code,obj,log]:
                shutil.copyfile(f,out/f.name)
            rec.update(command=candidate["command"],exit_code=0,axioms=candidate["axioms"],source_artifact=root.name)
            passed.add(name)
            break
    if name in passed:
        continue
    if row["stage"] == "primary" and name not in {"Regular14OffsetData","Regular14OffsetSound"}:
        rec["awaiting_stock_predecessor"] = 47867174791
        continue
    target = out / (name+".lean")
    target.write_bytes((base/"physical"/row["path"]).read_bytes())
    data = target.read_bytes()
    if hashlib.sha256(data).hexdigest()!=row["sha256"] or re.search(rb"\b(?:sorry|admit|native_decide|leanTrustCompiler)\b|^\s*(?:axiom|unsafe)\s",data,re.M):
        raise ValueError(name)
    cmd = ["lean","-j1","-o",name+".olean",target.name]
    proc = subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    log = proc.stdout+proc.stderr
    print(f"{name} exit={proc.returncode}\n{log}",flush=True)
    (out/(name+".log")).write_text(log)
    matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    ax = {k:sorted(x.strip() for x in v.split(",") if x.strip()) for k,v in matches}
    rec.update(command=cmd,exit_code=proc.returncode,axioms=ax)
    if proc.returncode==0 and audited(ax,row["audit"]):
        passed.add(name)
    (out/"receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
(out/"receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
required = {r["name"] for r in rows if r["stage"]=="delta"}
print("Accepted delta modules", sorted(passed & required),flush=True)
failed = sorted(required-passed)
if failed:
    print("Outstanding",failed,flush=True)
sys.exit(bool(failed))
