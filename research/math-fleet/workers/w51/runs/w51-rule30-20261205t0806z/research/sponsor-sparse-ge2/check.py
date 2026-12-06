import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

digest = lambda b: hashlib.sha256(b).hexdigest()
reports = []
all_passed = True
for mod in ["W51FinitePopulation","W51SponsorGE2","W51SponsorSparseSearch","W51SponsorSparseFast","W51SponsorSparseOrbit","W51SponsorSparse12","W51SponsorSparse16","W51SponsorSparseChunks","W51Sparse20Layer01","W51Sparse20Layer02","W51Sparse20Layer03","W51Sparse20Layer04","W51Sparse20Layer05","W51Sparse20Layer06","W51Sparse20Layer07","W51Sparse20Layer08","W51Sparse20Layer09","W51Sparse20Layer10","W51Sparse20Layer11","W51Sparse20Layer12","W51Sparse20Layer13","W51Sparse20Layer14","W51Sparse20Layer15","W51Sparse20Layer16","W51Sparse20Layer17","W51Sparse20Layer18","W51Sparse20Layer19","W51Sparse20Layer20","W51Sparse20Layer21","W51Sparse20Layer22","W51Sparse20Layer23","W51Sparse20Layer24","W51Sparse20Layer25","W51Sparse20Layer26","W51Sparse20Layer27","W51Sparse20Layer28","W51Sparse20Layer29","W51Sparse20Layer30","W51Sparse20Layer31","W51Sparse20Layer32","W51Sparse20Layer33","W51Sparse20Layer34","W51SponsorSparse20"]:
    src = Path(mod+".lean")
    data = src.read_bytes()
    expected = re.findall(rb"^#print axioms ([\w.]+)",data,re.M)
    assert expected and not re.search(rb"\b(sorry|admit|sorryAx|native_decide)\b",data)
    cmd = ["lean","-j1","--json","-o",mod+".olean",src.name]
    run = subprocess.run(cmd,capture_output=True)
    Path(mod+".stdout").write_bytes(run.stdout)
    Path(mod+".stderr").write_bytes(run.stderr)
    messages = [json.loads(line) for line in run.stdout.splitlines()]
    diagnostics = [msg for msg in messages if msg.get("severity") in ("error","warning")]
    axes = {}
    for msg in messages:
        if msg.get("severity") == "information":
            text = msg["data"]
            no = re.fullmatch(r"'([^']+)' does not depend on any axioms",text,re.S)
            ax = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
            if no: axes[no[1]]=[]
            if ax: axes[ax[1]]=[s.strip() for s in ax[2].split(",")]
    ok = run.returncode==0 and not run.stderr and not diagnostics and len(axes)==len(expected)
    ok = ok and all(any(n==e.decode() or n.endswith("."+e.decode()) for n in axes) for e in expected)
    ok = ok and all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in axes.values())
    out = Path(mod+".olean")
    ok = ok and out.exists()
    all_passed = all_passed and ok
    reports.append(dict(module=mod,command=cmd,source=digest(data),exit=run.returncode,axioms=axes,
        olean=digest(out.read_bytes()) if out.exists() else None,passed=ok,diagnostics=diagnostics))
    print(mod,run.returncode,ok,diagnostics,flush=True)
Path("checker.json").write_text(json.dumps(dict(source=os.environ["GITHUB_SHA"],
    sponsor="86e18fa1a764f0b208cb6de174422dfcc345dfdd",version=Path("version.txt").read_text(),modules=reports),indent=2)+"\n")
raise SystemExit(0 if all_passed else 1)
