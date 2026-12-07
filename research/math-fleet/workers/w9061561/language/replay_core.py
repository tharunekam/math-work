"""Run the exact core-only Lean certificate and persist every compiler command."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
work = ROOT / "kernel"
lean = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
names = sys.argv[3:] or ["PackedData", "PackedTransitions", *["PackedLayers"+str(k) for k in range(0,28,4)],
                          "PackedRecurrence", "PackedGrowth", "AllLengths"]
env = dict(os.environ, LEAN_PATH=str(work))
version = subprocess.check_output([lean, "--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
report = {"status":"running", "lean":version, "binary_sha256":hashlib.sha256(lean.read_bytes()).hexdigest(),
          "source":os.environ.get("GITHUB_SHA"),"working_directory":str(work), "steps":[]}
def save():
    out.write_text(json.dumps(report,indent=2)+"\n")
save()
for name in names:
    source = work / (name+".lean")
    data = source.read_bytes()
    declared = re.findall(r"^theorem ([a-z_0-9]+)", data.decode(), re.M)
    assert not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b",data)
    command=[str(lean),"-j1","-M550","-o",name+".olean",name+".lean"]
    t=time.monotonic()
    proc=subprocess.run(command,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=proc.stdout
    (work/(name+".stdout")).write_text(log)
    meta={"module":name,"command":command,"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"sha256":hashlib.sha256(data).hexdigest(),
          "exit":proc.returncode,"stdout":log,"wall_seconds":round(time.monotonic()-t,3),
          "peak_rss_kib_so_far":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    report["steps"].append(meta)
    save()
    print(name,proc.returncode,meta["wall_seconds"],log[:300],flush=True)
    if proc.returncode or re.search(r"(?:warning|error):",log):
        report["status"]="failed"
        save()
        raise SystemExit(1)
    axioms={}
    for n in declared:
        full="W9061561.Packed."+n
        m=re.search("'"+re.escape(full)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",log)
        if not m:
            raise ValueError("Missing axiom report for "+n)
        used={x.strip() for x in (m[1] or "").split(",") if x.strip()}
        assert used <= {"propext", "Classical.choice", "Quot.sound"}
        axioms[full]=sorted(used)
    meta["axioms"]=axioms
    meta["olean_sha256"]=hashlib.sha256((work/(name+".olean")).read_bytes()).hexdigest()
    save()
report["status"]="passed"
save()
