"""Inspect every tracked canonical destination for the exact stated sequence and its registered steps."""
from pathlib import Path
from urllib.request import Request, urlopen
from datetime import datetime, timezone
import json
import subprocess
import time

source = Path("upstream")
ref = subprocess.check_output(["git","-C",str(source),"rev-parse","HEAD"],text=True).strip()
listed = subprocess.check_output(["git","-C",str(source),"ls-tree","-r","HEAD","--","statements","reductions","proofs"],text=True)
targets = []
for entry in listed.splitlines():
    info, path = entry.split("\t")
    if "a401119" in path.lower():
        targets.append({"path":path,"blob":info.split()[2]})
url = "https://lefttosolve.com/api/problems/oeis-a401119"
for trial in range(4):
    try:
        req = Request(url+"?t="+str(time.time_ns()),headers={"User-Agent":"Open-Math-Research/1.0"})
        with urlopen(req,timeout=25) as response:
            problem=json.load(response)
        assert problem.get("id")=="oeis-a401119" and isinstance(problem["steps"],list)
        break
    except Exception:
        if trial==3:raise
        time.sleep(2**trial)
out=Path("results");out.mkdir(exist_ok=True)
(out/"problem-card.json").write_text(json.dumps(problem,indent=2)+"\n")
result={"read_at":datetime.now(timezone.utc).isoformat(),"canonical_head":ref,"registry_url":url,
        "canonical_paths":targets,"census_entries":len(listed.splitlines()),"registered_steps":problem["steps"],
        "proof_file":problem.get("proofFile"),"canonical_root_source":subprocess.check_output(
              ["git","-C",str(source),"show","HEAD:statements/oeis-a401119.lean"],text=True)}
(out/"canonical-destinations.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k!="canonical_root_source"}))
