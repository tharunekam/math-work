"""Compile the signed chart catalogue and preserve its kernel objects for downstream imports."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root = Path(os.environ["GITHUB_WORKSPACE"])
source = root / "source" / "research/math-fleet/workers/w50/runs/20261204-erdos132/"
base = root / "index-check"
objects = base / "objects"
logs = base / "logs"
objects.mkdir(parents=True, exist_ok=True)
logs.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(objects))
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("Unexpected stock compiler version: " + version)
revision = subprocess.check_output(["git","-C",str(root / "source"),"rev-parse","HEAD"],text=True).strip()
if revision != "ea4686d03c68e858a7cf819bf42fca9e0364dc5c":
    raise ValueError("Unexpected source checkout " + revision)

def compile_module(name):
    src = source / ("finite" if name.startswith("Reflected") else "certificates/six-colour/lower-five/lean") / (name + ".lean")
    path = objects / src.name
    shutil.copyfile(src, path)
    text = src.read_text(encoding="utf-8")
    expected = set(re.findall(r"^#print axioms (\S+)\s*$", text, re.M))
    command = ["lean","-j1","-o",name + ".olean",name + ".lean"]
    p = subprocess.run(command, cwd=objects, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = p.stdout.decode("utf-8",errors="replace")
    (logs / (name+".log")).write_bytes(p.stdout)
    audit = {n.rsplit(".",1)[-1]:[a.strip() for a in ax.split(",") if a.strip()]
             for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)}
    audit.update({n.rsplit(".",1)[-1]:[] for n in
                  re.findall(r"'([^']+)' does not depend on any axioms", output)})
    allowed = {"propext","Classical.choice","Quot.sound"}
    accepted = (p.returncode==0 and "sorryAx" not in output and not re.search(r"declaration uses [`']sorry[`']",output)
                and set(audit)=={item.rsplit(".",1)[-1] for item in expected}
                and all(set(ax)<=allowed for ax in audit.values()))
    result = dict(module=name, command=command, exit_status=p.returncode,
                  source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),
                  stdout_sha256=hashlib.sha256(p.stdout).hexdigest(), audits=audit, passed=accepted)
    if accepted:
        result["olean_sha256"] = hashlib.sha256((objects/(name+".olean")).read_bytes()).hexdigest()
    (logs / (name+".json")).write_text(json.dumps(result,indent=2)+"\n")
    print(name, "passed" if accepted else "FAILED", flush=True)
    if not accepted:
        print(output,flush=True)
    return result

records = []
base_names = ["ReflectedSparseCore","ReflectedGramCore","FiveSeedKeys","FiveSignedCore","FiveRootCore"]
for name in base_names:
    records.append(compile_module(name))
    if not records[-1]["passed"]:
        break
if len(records)==len(base_names) and all(r["passed"] for r in records):
    names = [f"FiveSigned{i:02d}" for i in range(17)] + [f"FiveRootPage{i:02d}" for i in range(24)]
    with ThreadPoolExecutor(max_workers=3) as pool:
        records.extend(pool.map(compile_module,names))
    accepted={r["module"] for r in records if r["passed"]}
    for tag,indices,aggregate in [("FiveSigned",17,"FiveSignedBank"),("FiveRootPage",24,"FiveRootBank")]:
        if all(f"{tag}{i:02d}" in accepted for i in range(indices)):
            records.append(compile_module(aggregate))
passed = len(records)==48 and all(r["passed"] for r in records)
(base / "receipt.json").write_text(json.dumps(dict(source_commit=revision,compiler=version,
    workflow_commit=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"], passed=passed,
    modules=records),indent=2)+"\n")
raise SystemExit(0 if passed else 1)
