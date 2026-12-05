"""Recompile the parity filter, the 22 original-row contradictions, and the attaining selector."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,kernel,audit
prior,build=(Path(v).resolve() for v in sys.argv[1:])
build.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
(build/"compiler.txt").write_text(version+"\n")
(build/"worker-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
for name in ["IntervalSearch","SpanBounds","Extrema","PackingCheck"]:
    path,oid=BASE[name]
    src=prior/path
    assert subprocess.check_output(["git","hash-object",src],text=True).strip()==oid
    shutil.copyfile(src,build/(name+".lean"))
    kernel(build,name)
local=json.loads((HERE.parent/"checker/unique45-local.json").read_text())
hashes={r["module"]:r["source_sha256"] for r in local["modules"]}
ordinary=["Parity","ParityJoin","TruthColumns","TruthSelections"]
certs=["UniquePacking","Unique45Composition"]+[f"Unique45Step{i:02}" for i in range(22)]+["Unique45"]
for name in ordinary+certs+["ExactJoin"]:
    src=(HERE if name in certs else HERE.parent/"lean")/(name+".lean")
    if name in hashes:assert hashlib.sha256(src.read_bytes()).hexdigest()==hashes[name]
    shutil.copyfile(src,build/src.name)
    kernel(build,name)
names=["represents","unique_if_singleton","unique_45_case","realizes_unique_45_case"]
verdict=audit(build,"AuditUnique45",[("ExactJoin","Erdos142Interval90.ExactJoin."+n) for n in names])
(build/"case-receipt.json").write_text(json.dumps({"compiler":version,"source_commit":os.environ["GITHUB_SHA"],
    "source_digests":hashes,"audited":verdict},indent=2)+"\n")
