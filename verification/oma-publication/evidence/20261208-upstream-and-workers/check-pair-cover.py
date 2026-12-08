"""Compile the stand-alone hereditary-pair theorem with the pinned ordinary Lean kernel."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

lean = Path(sys.argv[1]).resolve()
src = Path(sys.argv[2]).resolve()
out = Path("w382-pair-kernel").resolve()
out.mkdir(exist_ok=True)
data = src.read_bytes()
blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
assert blob == "2060a946e4d42ebe8a63868e0f97b014c683e973"
out_src = out / "PairCoverStandalone.lean"
out_src.write_bytes(data)
version = subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
args=[str(lean),"-o","PairCoverStandalone.olean",out_src.name]
start=time.monotonic()
with (out/"lean.log").open("wb") as log:
    run=subprocess.run(args,cwd=out,stdout=log,stderr=subprocess.STDOUT,timeout=2100,check=False)
elapsed=time.monotonic()-start
output=(out/"lean.log").read_text(errors="replace")
name="OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.HereditaryPairs.opposite_at_most_seventeen"
found=re.search(re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]",output)
none=name + "' does not depend on any axioms" in output
axioms=[] if none else sorted({a.strip() for a in found.group(1).split(",") if a.strip()}) if found else None
allowed={"propext","Classical.choice","Quot.sound"}
compiled=out/"PairCoverStandalone.olean"
report={"source_git_blob":blob,"source_sha256":hashlib.sha256(data).hexdigest(),
        "lean":version,"command":args,"exit":run.returncode,"elapsed_seconds":elapsed,
        "theorem":name,"axioms":axioms,"compiler_log_sha256":hashlib.sha256((out/"lean.log").read_bytes()).hexdigest(),
        "olean_bytes":compiled.stat().st_size if compiled.exists() else 0}
(out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
print("OMA_W382_PAIR_RECEIPT "+json.dumps(report,sort_keys=True),flush=True)
if run.returncode or axioms is None or not set(axioms).issubset(allowed) or not report["olean_bytes"]:
    print(output[-8000:],flush=True)
    raise SystemExit(1)
