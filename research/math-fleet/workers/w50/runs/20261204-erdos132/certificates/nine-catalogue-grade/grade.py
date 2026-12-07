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
source = root / "source" / "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/nine-anchor-charts"
base = root / "catalogue"
objects = base / "objects"
logs = base / "logs"
objects.mkdir(parents=True, exist_ok=True)
logs.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(objects))
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("Unexpected stock compiler version: " + version)
revision = subprocess.check_output(["git","-C",str(root / "source"),"rev-parse","HEAD"],text=True).strip()
if revision != "68ff66b24ed288b70d2577d66903c0b02f978c00":
    raise ValueError("Unexpected source checkout " + revision)

def compile_module(name):
    src = source / (name + ".lean")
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
for name in ["IntegralAnchor","IntegralAnchorCover","IntegralAnchorFrame"]:
    records.append(compile_module(name))
    if not records[-1]["passed"]:
        raise SystemExit(1)
pages = [f"IntegralChartPage{i:02d}" for i in range(94)]
with ThreadPoolExecutor(max_workers=2) as pool:
    records.extend(pool.map(compile_module,pages))
if all(row["passed"] for row in records):
    records.append(compile_module("IntegralNineCatalogue"))
accepted = len(records)==98 and all(row["passed"] for row in records)
receipt = dict(source_commit=revision, compiler=version, command_root="catalogue/objects",
               workflow_commit=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
               audited_page_declarations=sum(len(row["audits"]) for row in records if row["module"] in pages),
               passed=accepted, modules=records)
(base / "receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
if receipt["audited_page_declarations"]!=470:
    raise SystemExit("Unexpected number of directly audited chart declarations")
raise SystemExit(0 if accepted else 1)
