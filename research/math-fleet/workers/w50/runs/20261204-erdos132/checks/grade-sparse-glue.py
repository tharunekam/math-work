import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
stage = Path.cwd()
source = stage / "evidence" / "research/math-fleet/workers/w50/runs/20261204-erdos132/finite"
outputs = stage / "sparse-results"
outputs.mkdir(exist_ok=True)
env = {**os.environ,"LEAN_PATH":str(stage)}
report = {"lean":subprocess.check_output(["lean","--version"],text=True).strip(),
          "source":os.environ["GITHUB_SHA"],"modules":{}}
def compile(name, target, expected):
    c = ["lean","-j1","-o",str(target.with_suffix(".olean")),str(target)]
    q = subprocess.run(c,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env)
    log = q.stdout.decode("utf-8",errors="replace")
    (outputs / (name+".log")).write_text(log)
    print(name, q.returncode, flush=True)
    if q.returncode:
        print(log[-12000:],flush=True)
    decls = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    permitted = {"propext","Classical.choice","Quot.sound"}
    ok = q.returncode==0 and len(decls)>=expected and all(all(a.strip() in permitted for a in axs.split(",") if a.strip()) for _,axs in decls)
    report["modules"][name] = {"command":c,"exit":q.returncode,"sha256":hashlib.sha256(target.read_bytes()).hexdigest(),"declarations":decls,"passed":ok}
    (outputs/"receipt.json").write_text(json.dumps(report,indent=2))
    return ok
for n in ["ReflectedSparseCore","ReflectedGramCore"]:
    p = stage / (n+".lean")
    shutil.copyfile(source/p.name,p)
    if not compile(n,p,0):
        sys.exit(1)
failed = []
for p in sorted((outputs/"generated").glob("SparseGlueObstructions*.lean")):
    target = stage / p.name
    shutil.copyfile(p,target)
    if not compile(p.stem,target,target.read_text().count("#print axioms")):
        failed.append(p.stem)
print("FAILED",failed,flush=True)
sys.exit(bool(failed))
