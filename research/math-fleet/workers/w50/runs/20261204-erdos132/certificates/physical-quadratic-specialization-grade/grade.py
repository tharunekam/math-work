import hashlib
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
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
byname = {row["name"]:row for row in rows}
builtin = {"Mathlib", "Batteries", "Init", "Std"}
stores = []
for cache in sorted((base / "precomputed").glob("*")):
    records = cache / "receipts.json"
    pure = cache / "receipt.json"
    if records.is_file():
        index = {r["name"]:r for r in json.loads(records.read_text())}
        stores.append((cache,index,False))
    elif pure.is_file():
        info = json.loads(pure.read_text())
        if info.get("compiler") != version:
            continue
        index = {r["module"]:r for r in info["modules"]}
        stores.append((cache,index,True))

def reusable(cache,index,pure,name,seen=None):
    if seen is None:
        seen=set()
    if name in seen:
        return True
    seen.add(name)
    row = byname.get(name)
    info = index.get(name)
    if row is None or info is None:
        return False
    obj = (cache / "objects" if pure else cache) / (name.replace(".","/") + ".olean")
    src = obj.with_suffix(".lean")
    log = cache / "logs" / (name + ".log") if pure else cache / (name + ".log")
    if not obj.is_file() or not src.is_file() or not log.is_file():
        return False
    if hashlib.sha256(src.read_bytes()).hexdigest() != row["sha256"]:
        return False
    if pure:
        if not info.get("passed") or info["exit_status"] != 0 or info["source_sha256"] != row["sha256"]:
            return False
        if hashlib.sha256(obj.read_bytes()).hexdigest() != info["olean_sha256"]:
            return False
        if hashlib.sha256(log.read_bytes()).hexdigest() != info["stdout_sha256"]:
            return False
        ax = info["audits"]
    else:
        if info.get("exit_code") != 0 or info.get("lean_version") != version or info.get("sha256") != row["sha256"]:
            return False
        ax = info["axioms"]
    if not audited(ax,row["audit"]):
        return False
    return all(reusable(cache,index,pure,d,seen) for d in row["imports"] if d.split(".")[0] not in builtin)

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

def run_row(row):
    name = row["name"]
    rec = {"name":name, "sha256":row["sha256"], "commit":row["commit"], "lean_version":version}
    miss = [m for m in row["imports"] if m.split(".")[0] not in builtin and m not in passed]
    if miss:
        rec["blocked_by"] = miss
        return rec
    for cache, index, pure in stores:
        if not reusable(cache,index,pure,name):
            continue
        info = index[name]
        prefix = cache / "objects" if pure else cache
        obj = prefix / (name.replace(".","/")+".olean")
        src = obj.with_suffix(".lean")
        log = cache / "logs" / (name+".log") if pure else cache / (name+".log")
        for input_path, target_path in [(obj,out/obj.relative_to(prefix)),(src,out/src.relative_to(prefix)),(log,out/(name+".log"))]:
            target_path.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(input_path,target_path)
        rec.update(command=info["command"],exit_code=0,axioms=info["audits"] if pure else info["axioms"],
                   source_artifact=cache.name,olean_sha256=hashlib.sha256(obj.read_bytes()).hexdigest())
        return rec
    target = out / (name.replace(".","/")+".lean")
    target.parent.mkdir(exist_ok=True,parents=True)
    repo = row.get("repository",os.environ["GITHUB_REPOSITORY"])
    url = "repos/"+repo+"/contents/"+row["path"]+"?ref="+row["commit"]
    cached = base / "signed" / row["path"]
    if repo == os.environ["GITHUB_REPOSITORY"] and cached.is_file() and hashlib.sha256(cached.read_bytes()).hexdigest()==row.get("original_sha256",row["sha256"]):
        data=cached.read_bytes()
    else:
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
        rec["olean_sha256"] = hashlib.sha256((out / (name.replace(".","/")+".olean")).read_bytes()).hexdigest()
    return rec
pending = {row["name"]: row for row in rows}
done = set()
with ThreadPoolExecutor(max_workers=2) as pool:
    active = {}
    while pending or active:
        ready = [name for name,row in pending.items()
                 if all(dep in done for dep in row["imports"] if dep.split(".")[0] not in builtin)]
        for name in ready[:2-len(active)]:
            row=pending.pop(name)
            active[pool.submit(run_row,row)] = name
        if not active:
            raise RuntimeError(("unresolved module dependency", pending))
        future = next(as_completed(active))
        name=active.pop(future)
        try:
            result=future.result()
        except Exception as exc:
            result={"name": name,"exception":repr(exc)}
            print(name,"FAILED:",repr(exc),flush=True)
        receipts.append(result)
        if result.get("exit_code")==0 and audited(result.get("axioms",{}),byname[name]["audit"]):
            passed.add(name)
        done.add(name)
        (out/"receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
(out/"receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
required = set(byname)
print("Accepted actual real-coordinate specialization modules", sorted(passed & required),flush=True)
failed = sorted(required-passed)
if failed:
    print("Outstanding",failed,flush=True)
sys.exit(bool(failed))
