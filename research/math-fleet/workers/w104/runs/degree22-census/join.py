"""Build the entire finite theorem from canonical sources; save each independent checker result."""
import concurrent.futures
import hashlib
import json
import os
from graphlib import TopologicalSorter
from pathlib import Path
import shutil
import subprocess
import sys

base=Path(os.environ["GITHUB_WORKSPACE"])
packet=Path(__file__).resolve().parent
workers=base/"evidence/research/math-fleet/workers"
w104=workers/"w104/runs"
w23=workers/"w23/runs/20261204-a401119"
packed=w104/"gold-character/formal"
sources=base/"degree22-complete"
results=base/"results"
sources.mkdir(exist_ok=True)
results.mkdir(exist_ok=True)
for script, args in [
    (w104/"degree22-kernel/generate.py",[w23/"staged/115",packed/"degree22/primitive.csv.gz",sources]),
    (packet/"chart.py",[packed/"base11/base11.csv",packed/"degree22/primitive.csv.gz",w104/"degree44/base22.csv",sources]),
    (packet/"upper.py",[sources])]:
    subprocess.run([sys.executable,"-I",str(script),*map(str,args)],check=True)

def copy(src,dest):
    out=sources/dest
    out.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,out)

canonical = base/"checker/statements/oeis-a401119.lean"
if hashlib.sha256(canonical.read_bytes()).hexdigest() != "dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737":
    raise ValueError("The canonical A401119 statement differs from the pinned prerequisite")
copy(canonical,"OMAStatements/S_oeis_a401119.lean")
for name in ["Degree22NormalizationArithmetic","Degree22Normalization","Degree22Upper","Degree22Exact"]:
    copy(packet/(name+".lean"),name+".lean")
copy(packed/"PackedWitness.lean","PackedWitness.lean")
copy(packed/"PackedArithmetic.lean","FleetResearch/W23/A401119/PackedArithmetic.lean")
copy(packed/"base11/BaseEleven.lean","BaseEleven.lean")
def modules_imported(path):
    return [line.split()[1] for line in path.read_text().splitlines() if line.startswith("import ")]
def module_path(module):
    return sources/(module.replace(".","/")+".lean")
def imports(module):
    file=module_path(module)
    if not file.exists():
        if module.startswith("FleetResearch.W23.A401119."):
            copy(w23/"formal"/(module.rsplit(".",1)[1]+".lean"),file.relative_to(sources))
        else:
            raise FileNotFoundError(module)
    return [m for m in modules_imported(file) if m not in ("Init","Mathlib") and not m.startswith("Mathlib.")]
dependencies={}
def resolve(module):
    if module in dependencies: return
    dependencies[module]=imports(module)
    for dep in dependencies[module]: resolve(dep)
resolve("Degree22Exact")
sorter=TopologicalSorter(dependencies)
sorter.prepare()
env=os.environ.copy()
old=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
env["LEAN_PATH"]=os.pathsep.join([str(sources),*old])
records={}
def compile_one(module):
    p=module_path(module)
    relative=p.relative_to(sources)
    command=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",str(p.with_suffix(".olean")),str(p)]
    run=subprocess.run(command,cwd=sources,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    text=run.stdout
    (results/(module+".log")).write_text(text)
    warnings=[s for s in text.splitlines() if "warning:" in s]
    if module=="OMAStatements.S_oeis_a401119":
        expected = f"{p}:33:8: warning: declaration uses `sorry`"
        warnings = [line for line in warnings if line != expected]
    good=run.returncode==0 and not warnings and "error:" not in text and "sorryAx" not in text
    audits=[s for s in text.splitlines() if "depends on axioms:" in s or "does not depend on any axioms" in s]
    for s in audits:
        if "depends on axioms:" in s:
            good=good and not(set(s.split("[")[-1].rstrip("]").split(", "))-
                              {"propext","Classical.choice","Quot.sound"})
    if module=="Degree22Exact": good=good and len(audits)==1 and "dimension_twenty_two_exact" in audits[0]
    rec=dict(module=module,path=str(relative),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
             status="accepted" if good else "failed",exit_code=run.returncode,audits=audits)
    (results/(module+".json")).write_text(json.dumps(rec,indent=2)+"\n")
    print(module,rec["status"],flush=True)
    if not good: print(text[-10000:],flush=True)
    return rec

with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    while sorter.is_active():
        ready=sorter.get_ready()
        todo=[]
        for m in ready:
            blockers=[k for k in dependencies[m] if records[k]["status"]!="accepted"]
            if blockers:
                records[m]=dict(module=m,status="blocked",dependencies=blockers)
            else: todo.append(m)
        for r in pool.map(compile_one,todo): records[r["module"]]=r
        for m in ready: sorter.done(m)
success=records["Degree22Exact"]["status"]=="accepted"
manifest=dict(commit=os.environ["GITHUB_SHA"],lean=subprocess.check_output(["lean","--version"],text=True).strip(),
              goal="OMA.S_oeis_a401119.a 22 = 21",accepted=success,records=list(records.values()))
(results/"degree22.json").write_text(json.dumps(manifest,indent=2)+"\n")
raise SystemExit(0 if success else 1)
