"""Compile the generated proof modules topologically and audit a fresh import."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path.cwd()
sources = root/"apex-sources"
logs = root/"apex-logs"
logs.mkdir(exist_ok=True)
env = os.environ | json.loads((root/"support/runtime.json").read_text())["vars"]
env["LEAN_PATH"] = str(sources) + os.pathsep + env["LEAN_PATH"]
compiler = Path(os.environ["RUNNER_TEMP"])/"w113-lean/bin/lean"
version = subprocess.check_output([compiler,"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
modules = {f.stem: f for f in sources.glob("*.lean")}
assert len(modules)==13
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
checks = {}
def compile_module(name):
    if name in checks:
        return
    f = modules[name]
    for dep in re.findall(r"^import (Apex\w+)$",f.read_text(),re.M):
        compile_module(dep)
    args = [str(compiler), "-j1", "-o", name+".olean", f.name]
    print("Compiling", name, flush=True)
    proc = subprocess.run(args, cwd=sources, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    data=proc.stdout.decode(errors="replace")
    (logs/(name+".log")).write_text(data)
    if proc.returncode or re.search(r"declaration uses .sorry.|error:|sorryAx",data):
        print(data[:12000],flush=True)
        raise RuntimeError(name+" failed")
    print(data[:3000],flush=True)
    obj=sources/(name+".olean")
    assert obj.stat().st_size>0
    checks[name]={"source":digest(f),"object":digest(obj),"command":args}
    (logs/"receipt.json").write_text(json.dumps({"head":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
        "compiler":version,"modules":checks},indent=2)+"\n")
compile_module("ApexChecked")
assert len(checks)==13
fresh = sources/"Fresh.lean"
fresh.write_text("import ApexChecked\n#print axioms ApexDeleted.sparseHalfNine\n#print axioms ApexDeleted.sparseHalfThree\n")
audit = subprocess.run([compiler,"-j1",fresh.name],cwd=sources,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(audit.stdout,flush=True)
audit.check_returncode()
(logs/"fresh-axioms.log").write_text(audit.stdout)
for theorem in ("Nine","Three"):
    match = re.search(r"'ApexDeleted\.sparseHalf"+theorem+r"' depends on axioms:\s*\[([^\]]*)\]",audit.stdout)
    assert match and set(map(str.strip,match[1].split(","))) <= {"propext","Quot.sound","Classical.choice"}
