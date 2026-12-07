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
out = base / "weighted-old-check"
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
for dirname in ["previous", "tracePassed", "canonicalShared"]:
    root = base / dirname
    f = root / "receipts.json"
    manifest = root / "inputs.json"
    if f.exists() and manifest.exists():
        stores.append((root, {r["name"]:r for r in json.loads(f.read_text())},
                       {r["name"]:r for r in json.loads(manifest.read_text())}))

current_rows = {r["name"]: r for r in rows}
def closure_matches(name, old):
    row = current_rows[name]
    prior = old.get(name)
    return (prior is not None and prior["sha256"] == row["sha256"] and
            prior["imports"] == row["imports"] and
            all(closure_matches(d, old) for d in row["imports"] if d in current_rows))

# The original conjecture is projected exactly as in the upstream project's
# existing physical root verifier. Verify both the original and projection.
def filtered(txt):
    out=[]; i=0; nesting=0; string=False
    while i<len(txt):
        if nesting:
            if txt.startswith("/-",i): nesting+=1; i+=2
            elif txt.startswith("-/",i): nesting-=1; i+=2
            else:
                if txt[i]=="\n": out.append("\n")
                i+=1
        elif string:
            if txt[i]=="\\": i+=2
            elif txt[i]=='"': string=False; i+=1
            else: i+=1
        elif txt.startswith("/-",i): nesting=1; out.append(" "); i+=2
        elif txt.startswith("--",i):
            pos=txt.find("\n",i)
            i=len(txt) if pos<0 else pos
        elif txt[i]=='"': string=True; out.append('""'); i+=1
        else: out.append(txt[i]); i+=1
    if nesting or string: raise ValueError("unterminated source comment or string")
    return "".join(out)

def audited(axioms, targets):
    return (all(set(v) <= allowed for v in axioms.values()) and
            all(any(k.rsplit(".",1)[-1] == n for k in axioms) for n in targets))

mathlib = subprocess.check_output(["git","rev-parse","HEAD"],cwd=base/"formal/.lake/packages/mathlib",text=True).strip()
if mathlib != "0df444a360eaa60ab8c11dca51a86af692955474" or "819816b2e0a3" not in version:
    raise RuntimeError((mathlib,version))

for row in rows:
    name = row["name"]
    rec = {"name":name, "sha256":row["sha256"], "commit":row["commit"], "lean_version":version}
    receipts.append(rec)
    miss = [m for m in row["imports"] if m.split(".")[0] not in {"Mathlib","Init","Std"} and m not in passed]
    if miss:
        rec["blocked_by"] = miss
        continue
    for root, index, old_rows in stores:
        if not closure_matches(name, old_rows):
            continue
        candidate = index.get(name, {})
        code = root / (name.replace(".","/")+".lean")
        obj = root / (name.replace(".","/")+".olean")
        log = root / (name+".log")
        if (candidate.get("sha256") == row["sha256"] and candidate.get("lean_version") == version and
            candidate.get("exit_code") == 0 and audited(candidate.get("axioms",{}),row["audit"]) and
            code.exists() and obj.exists() and log.exists() and hashlib.sha256(code.read_bytes()).hexdigest()==row["sha256"]):
            for f in [code,obj,log]:
                dest = out/f.relative_to(root)
                dest.parent.mkdir(exist_ok=True,parents=True)
                shutil.copyfile(f,dest)
            rec.update(command=candidate["command"],exit_code=0,axioms=candidate["axioms"],source_artifact=root.name)
            passed.add(name)
            break
    if name in passed:
        continue
    target = out / (name.replace(".","/")+".lean")
    target.parent.mkdir(exist_ok=True,parents=True)
    repo = row.get("repository",os.environ["GITHUB_REPOSITORY"])
    url = "repos/"+repo+"/contents/"+row["path"]+"?ref="+row["commit"]
    data = subprocess.check_output(["gh","api","-H","Accept: application/vnd.github.raw+json",url])
    if "original_sha256" in row:
        assert hashlib.sha256(data).hexdigest()==row["original_sha256"]
        (out/"canonical-original.lean").write_bytes(data)
        data, replacements = re.subn(rb"^theorem main :\n([\s\S]*?) := by\n  sorry\n",lambda m:b"def targetStatement : Prop :=\n"+m[1]+b"\n",data,flags=re.M)
        assert replacements==1
    target.write_bytes(data)
    if hashlib.sha256(data).hexdigest()!=row["sha256"] or re.search(r"\b(?:sorry|sorryAx|admit|native_decide|leanTrustCompiler|unsafe|axiom)\b",filtered(data.decode())):
        raise ValueError(name)
    cmd = ["lean","-j1","-o",name.replace(".","/")+".olean",str(target.relative_to(out))]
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
required = {r["name"] for r in rows if r["stage"]=="new"}
print("Accepted weighted incidence and canonical modules", sorted(passed & required),flush=True)
failed = sorted(required-passed)
if failed:
    print("Outstanding",failed,flush=True)
sys.exit(bool(failed))
