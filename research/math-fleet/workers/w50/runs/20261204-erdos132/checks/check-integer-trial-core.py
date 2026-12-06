"""Run the stock Lean kernel on literal certificates without a Mathlib download."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import re

base=Path(os.environ["GITHUB_WORKSPACE"])
root=base/"evidence"/"research/math-fleet/workers/w50/runs/20261204-erdos132"
build=base/"kernel-stage";build.mkdir(exist_ok=True)
logs=base/"results";logs.mkdir(exist_ok=True)
env=os.environ.copy();env["LEAN_PATH"]=str(build)
lean=shutil.which("lean")
record={"commit":os.environ["GITHUB_SHA"],"lean":subprocess.check_output([lean,"--version"], text=True).strip(),"modules":{}}
sources=[root/"finite"/(x+".lean") for x in ("ReflectedSparseCore","ReflectedGramCore","IntegerHittingCore","IntegerGramCore","IntegerCasesCore")]
sources.extend(sorted((root/"finite/trial-patterns").glob("*.lean")))
assert len(sources)==8
for src in sources:
    shutil.copyfile(src,build/src.name)
    cmd=[lean,"-j1","-o",src.stem+".olean",src.name]
    output=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw=output.stdout.decode("utf-8",errors="replace").replace("\r\n","\n")
    print("::group::"+src.stem,flush=True);print("+ "+" ".join(cmd),flush=True)
    sha=hashlib.sha256(src.read_bytes()).hexdigest();print(sha+"  "+src.name,flush=True)
    print(raw,flush=True)
    txt=logs/(src.stem+".log");txt.write_text(raw,encoding="utf-8")
    audit=subprocess.run([sys.executable,str(root/"checks/audit_lean_log.py"),str(src),str(txt)])
    marker=src.parent.name!="trial-patterns" or bool(re.search(r"bank' (?:does not depend on any axioms|depends on axioms:)",raw))
    record["modules"][src.stem]={"command":cmd,"sha256":sha,"exit_code":output.returncode,"audit_exit":audit.returncode,"printed_bank_audit":marker}
    (logs/"kernel-receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print("Lean exit "+str(output.returncode),flush=True);print("::endgroup::",flush=True)
    if output.returncode or audit.returncode or not marker:
        sys.exit(1)
