"""Compile the independent circle incidence, support and semicircle lemmas."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

geometry = Path(__file__).resolve().parent
source = geometry.parent
project, build, receipts = (Path(x).resolve() for x in sys.argv[1:4])
build.mkdir(parents=True,exist_ok=True)
receipts.mkdir(parents=True,exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str,[build,project/".lake/build/lib/lean",
                                         *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))]))
version = subprocess.check_output(["lean","--version"],env=env,text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
def head(p):
    return subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"],text=True).strip()
assert head(project)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = head(project/".lake/packages/mathlib")
assert mathlib=="0df444a360eaa60ab8c11dca51a86af692955474"
modules = [
    ("HullCircles",geometry,"Erdos132.HullCircles.two_circles_one_side"),
    ("LineDistance",geometry,"Erdos132.LineDistance.six_obstruction"),
    ("ShellFrequencyTable",geometry,"Erdos132.ShellFrequencyTable.twentyfour_ratios"),
    ("ShellFrequency",geometry,"Erdos132.ShellFrequency.actual_ratio"),
    ("RationalShellSpectrum",geometry,"Erdos132.RationalShell.mann_order_candidates"),
    ("RationalRadialTrace",geometry,"Erdos132.RadialTrace.two_root_traces"),
    ("CircleSpectrumBudget",geometry,"Erdos132.CircleSpectrumBudget.threshold"),
    ("RightSemicircle",geometry,"Erdos132.DiameterEndpoints.middle_strict_distance"),
    ("IncidenceBudget",source/"incidence",None),
    ("CircleIncidence",source/"incidence",None),
    ("CirclePinsAll",source/"certificates/near-convex","Erdos132.CirclePins.pins_all"),
]
status = {}
approved = {"propext","Quot.sound","Classical.choice"}
for name, folder, target in modules:
    committed = subprocess.check_output(["git","-C",str(folder),"show","HEAD:./"+name+".lean"])
    assert committed and (folder/(name+".lean")).read_bytes().replace(b"\r\n",b"\n") == committed
    path = build/(name+".lean")
    path.write_bytes(committed)
    cmd = ["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
    print("+",*cmd,flush=True)
    proc = subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw = proc.stdout
    (receipts/(name+".log")).write_bytes(raw)
    out = raw.decode("utf-8",errors="replace")
    print(out,flush=True)
    print("EXIT",proc.returncode,name,flush=True)
    rows = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out,re.M)
    valid = (proc.returncode==0 and "sorryAx" not in out and not re.search(r"declaration uses [`']sorry[`']",out)
             and (not target or target in dict(rows)) and
             all({x.strip() for x in a.split(",") if x.strip()}<=approved for _,a in rows))
    status[name] = {"command":cmd,"exit_status":proc.returncode,"accepted":bool(valid),"axioms":dict(rows),
                    "source_sha256":hashlib.sha256(committed).hexdigest(),"stdout_sha256":hashlib.sha256(raw).hexdigest()}
    if valid:
        status[name]["olean_sha256"]=hashlib.sha256((build/(name+".olean")).read_bytes()).hexdigest()
    (receipts/"modules.json").write_text(json.dumps(status,indent=2)+"\n",encoding="utf-8")
result={"compiler":version,"mathlib":mathlib,"commit":os.environ.get("GITHUB_SHA"),"modules":status}
(receipts/"grade.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
assert all(x["accepted"] for x in status.values()),"Inspect per-module transcripts"
