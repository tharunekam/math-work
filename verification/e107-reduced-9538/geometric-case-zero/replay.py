"""Run the pinned Lean compiler, independent object checker, and declaration axiom audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from datetime import datetime, timezone

here = Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("release",type=Path,help="root of the stock Lean 4.33.1 Linux release")
parser.add_argument("--candidate",type=Path,help="original source file; if supplied, re-extract all pinned declarations")
args=parser.parse_args()
release=args.release.resolve()
source=here/"E107CaseZero.lean"
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
if args.candidate:
    subprocess.run([sys.executable,str(here/"assemble.py"),str(args.candidate.resolve())],check=True)
env={**os.environ,"PATH":str(release/"bin")+os.pathsep+os.environ["PATH"],
     "LEAN_PATH":str(here)+(os.pathsep+os.environ["E107_INIT_CACHE"] if os.getenv("E107_INIT_CACHE") else ""),
     "LEAN_NUM_THREADS":"1","MALLOC_ARENA_MAX":"1","MIMALLOC_EAGER_COMMIT":"0","MIMALLOC_PURGE_DELAY":"0"}
lean=str(release/"bin/lean")
checker=str(release/"bin/leanchecker")
version=subprocess.check_output([lean,"--version"],text=True,env=env).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
params=["-j1","-M700","-DElab.async=false","-DwarningAsError=true"]
receipt={"candidate":json.loads((here/"source-spans.json").read_text())["candidate_sha256"],
         "original_source_commit":"5a52c03597736eac072fbce658ca8365b7544667",
         "scope":"Five signs under original Laws or RowLaws; seven clauses; 18 classified sign cases",
         "lean":version,"executables_sha256":{Path(p).name:digest(Path(p)) for p in [lean,checker]},
         "utc":datetime.now(timezone.utc).isoformat(),"results":[]}
for stage,cmd in [
    ("compile",[lean,*params,"-o","E107CaseZero.olean","E107CaseZero.lean"]),
    ("kernel",[checker,"E107CaseZero"]),
    ("axioms",[lean,*params,"Audit.lean"])
]:
    start=time.monotonic()
    proc=subprocess.run(cmd,cwd=here,env=env,capture_output=True)
    log=here/(stage+".log"); log.write_bytes(proc.stdout+proc.stderr)
    receipt["results"].append({"stage":stage,"argv":[Path(cmd[0]).name,*cmd[1:]],"exit":proc.returncode,
                              "seconds":round(time.monotonic()-start,3),"log_sha256":digest(log)})
    (here/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    if proc.returncode:
        print(log.read_text(),file=sys.stderr); sys.exit(1)
axioms={}
for line in (here/"axioms.log").read_text().splitlines():
    name,*rest=re.findall("'([^']+)'",line)
    if 'does not depend on any axioms' in line:
        used=[]
    else:
        used=re.search(r"depends on axioms: \[(.*?)\]",line).group(1).split(", ")
    assert set(used) <= {"propext","Classical.choice","Quot.sound"}, (name,used)
    axioms[name]=used
expected=[l.split()[-1] for l in (here/"Audit.lean").read_text().splitlines() if l.startswith("#print axioms ")]
assert list(axioms)==expected
receipt["axioms"]=axioms
receipt["files_sha256"]={n:digest(here/n) for n in ["E107CaseZero.lean","E107CaseZero.olean","Audit.lean","Proof.lean.inc","assemble.py","replay.py","source-spans.json"]}
(here/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps({s["stage"]:s["exit"] for s in receipt["results"]}))
