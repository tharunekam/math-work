"""Check signed instances and use native Lean to grade the universal Eisenstein result."""
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
from pathlib import Path

packet=Path(os.environ["GITHUB_WORKSPACE"])/"evidence"/"research/math-fleet/workers/w50/runs/20261204-erdos132"
out=Path(os.environ["GITHUB_WORKSPACE"])/"checked"
out.mkdir()
primes=[p for p in range(2,198) if p%3==2 and all(p%k for k in range(2,math.isqrt(p)+1))]
tested=positive=0
for p in primes:
    for e in range(8):
        q=p**e
        for u in range(-32,33):
            for v in range(-32,33):
                left=(u*u-u*v+v*v)%(q*q)==0
                right=u%q==0 and v%q==0
                if left != right:
                    raise ValueError((p,e,u,v))
                tested+=1
                positive+=left
if (tested,positive)!=(811200,103280):
    raise ValueError("finite reference totals differ")
print(tested,"exact signed samples passed, including p=2, e=0, and the zero pair",flush=True)
src=out/"EisensteinInert.lean"
shutil.copyfile(packet/"finite"/src.name,src)
source=hashlib.sha256(src.read_bytes()).hexdigest()
version=subprocess.check_output(["lean.exe","--version"],text=True).strip()
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("unrecognized native Lean toolchain")
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ["LEAN_PATH"])
cmd=["lean.exe","-j1","-o","EisensteinInert.olean",src.name]
revision=subprocess.check_output(["git","-C",str(Path(os.environ["GITHUB_WORKSPACE"])/"evidence"),
                                  "rev-parse","HEAD"],text=True).strip()
print(revision,version,flush=True)
print(source,src.name,flush=True)
print("+"," ".join(cmd),flush=True)
res=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
raw=res.stdout.decode("utf-8-sig")
print(raw,end="",flush=True)
log=out/"EisensteinInert.log"
log.write_text(raw,encoding="utf-8")
res.check_returncode()
subprocess.run([sys.executable,str(packet/"checks/audit_lean_log.py"),str(src),str(log)],check=True)
obj=out/"EisensteinInert.olean"
receipt={"version":version,"command":cmd,"source_commit":revision,"source_sha256":source,
         "object_sha256":hashlib.sha256(obj.read_bytes()).hexdigest(),"exit":0,
         "samples":tested,"divisible_samples":positive,"stdout":raw}
(out/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print("Eisenstein norm prime-power equivalence passed, exit status 0",flush=True)
