"""Rebuild the original upstream proof, then the exact-source Paley model."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

workspace = Path.cwd()
work = workspace / "work"
oma = workspace / "upstream"
mathlib = workspace / "mathlib"
out = workspace / "audit"
stage = workspace / "stage"
objects = workspace / "objects"
for p in (out, stage, objects):
    p.mkdir(parents=True, exist_ok=True)

prefix = "research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/maximum-trace-refinement/published-increment/"
upstream_pin = "343455ced77db8b6a5355181bf54ec19b1b25bf2"
mathlib_pin = "0df444a360eaa60ab8c11dca51a86af692955474"
acceptable = {"propext","Quot.sound","Classical.choice"}

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def sha(b):
    return hashlib.sha256(b).hexdigest()

def objsha(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode() + b).hexdigest()

def source(repo, path):
    b = git(repo, "show", "HEAD:"+path)
    pin = git(repo,"rev-parse","HEAD:"+path).decode().strip()
    assert objsha(b) == pin, path
    return b, pin

assert git(oma,"rev-parse","HEAD").decode().strip() == upstream_pin
assert git(mathlib,"rev-parse","HEAD").decode().strip() == mathlib_pin
lean = os.environ["NATIVE_LEAN"]
version = subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
lakepath = subprocess.check_output(["lake","env",sys.executable,"-c",
    "import os;print(os.environ['LEAN_PATH'])"],cwd=mathlib,text=True).strip()
env = dict(os.environ, LEAN_PATH=str(objects)+os.pathsep+lakepath)
receipt = {"upstream":upstream_pin,"mathlib":mathlib_pin,"lean":version,
    "research_commit":git(work,"rev-parse","HEAD").decode().strip(),"rows":[]}

# The original statement module contains the registered open declaration.
# Its implementation is never used by the audited proof or any Paley result.
rows = [
    ("OMAStatements.S_itp_shannon_capacity_c7",oma,"statements/itp-shannon-capacity-c7.lean",False,0),
    ("OMAReductions.R_itp_shannon_capacity_c7_R1",oma,"reductions/itp-shannon-capacity-c7.R1.lean",True,0),
    ("PaleyUpstreamOddCycle",oma,"proofs/itp-shannon-capacity-c7.R1.H1.lean",True,0),
    ("PaleyUpstreamOddCycleAudit",None,None,True,1),
]
for name, count in [("RamseyPaleyBase",5),("RamseyPaleyCompression",6),
        ("RamseyPaleyC5",2),("RamseyPaleySlices",2),("RamseyPaleyActual",1),
        ("RamseyPaleyLower",1),("RamseyPaleyLimit",3)]:
    rows.append((name,work,prefix+name+".lean",True,count))

for name, repo, path, strict, expected in rows:
    if repo is None:
        body = b"import PaleyUpstreamOddCycle\n#print axioms OMA.solution\n"
        pin = objsha(body)
    else:
        body,pin = source(repo,path)
    rel = Path(*name.split("."))
    f = stage / rel.with_suffix(".lean")
    obj = objects / rel.with_suffix(".olean")
    f.parent.mkdir(exist_ok=True,parents=True)
    obj.parent.mkdir(exist_ok=True,parents=True)
    f.write_bytes(body)
    cmd = [lean,"-j1","-DElab.async=false",f"-DwarningAsError={str(strict).lower()}",
        "--json","--root="+str(stage),"-o",str(obj),str(f)]
    t = time.monotonic()
    p = subprocess.run(cmd,cwd=mathlib,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    logs = p.stdout
    (out/(name+".log")).write_bytes(logs)
    ds = []
    for line in logs.decode("utf-8","replace").splitlines():
        try:
            d = json.loads(line)
            if isinstance(d,dict):
                ds.append(d)
        except json.JSONDecodeError:
            pass
    audits = {}
    errors = [a for a in ds if a.get("severity")=="error" or (strict and a.get("severity")=="warning")]
    for a in ds:
        msg = a.get("data","")
        if not isinstance(msg,str):
            continue
        m = re.search(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",msg)
        if m:
            audits[m[1]] = [s.strip() for s in m[2].split(",") if s.strip()]
        free = re.search(r"'([^']+)' does not depend on any axioms",msg)
        if free:
            audits[free[1]] = []
    if p.returncode or errors:
        print(json.dumps({"module":name,"exit":p.returncode,"diagnostics":errors},ensure_ascii=True),flush=True)
    # Original source may also audit its own statements. Every such audit
    # must meet the approved axiom bound, and explicit requested names below do too.
    ok = (p.returncode == 0 and not errors and obj.is_file()
        and (expected == 0 or len(audits)==expected)
        and all(set(v)<=acceptable for v in audits.values()))
    row = {"name":name,"source_path":path,"source_blob":pin,"source_sha256":sha(body),
        "command":cmd,"seconds":round(time.monotonic()-t,3),"exit":p.returncode,"sha256_stdout":sha(logs),
        "sha256_olean":sha(obj.read_bytes()) if obj.exists() and p.returncode==0 else None,
        "audits":audits,"accepted":ok}
    receipt["rows"].append(row)
    receipt["accepted"] = ok and len(receipt["rows"])==len(rows)
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(f"{name}: exit={p.returncode}, audits={len(audits)}, accepted={ok}",flush=True)
    if not ok:
        sys.exit(1)
