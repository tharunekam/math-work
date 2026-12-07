from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
root = Path(__file__).resolve().parent
dst = Path(sys.argv[1]).resolve()
dst.mkdir(exist_ok=True,parents=True)
env = dict(os.environ)
env["LEAN_PATH"] = str(dst) + os.pathsep + env.get("LEAN_PATH","")
ver = subprocess.check_output(["lean","--version"], env=env, text=True).strip()
if "4.33.1" not in ver or "819816b2e0a3" not in ver:
    raise ValueError(ver)
record = {"source_revision":env["GITHUB_SHA"], "lean":ver, "checks":[]}
for name in ["NineCutCore","NineCutData"] + ["NineCutPage%02d"%j for j in range(8)] + ["NineCutExhaustive","NineCutHamiltonian"]:
    data = (root / (name+".lean")).read_bytes()
    (dst / (name+".lean")).write_bytes(data)
    cmd = ["lean","-j1","-o",name+".olean",name+".lean"]
    p = subprocess.run(cmd, cwd=dst, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log=p.stdout.decode("utf8")
    print(name,log,flush=True)
    record["checks"].append({"source_sha256":hashlib.sha256(data).hexdigest(),"command":cmd,"exit":p.returncode,"output":log})
    (dst/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    if p.returncode: raise SystemExit(p.returncode)
    if "warning:" in log or "error:" in log or "sorryAx" in log: raise RuntimeError(name)
    expected = re.findall(r"^#print axioms ([\w.]+)",data.decode("utf8"),re.M)
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
    if set(expected)!={n for n,_ in reports} or len(expected)!=len(reports): raise RuntimeError("incomplete "+name)
    for n,ax in reports:
        if ax and set(s.strip() for s in ax.split(","))-{"propext","Quot.sound","Classical.choice"}: raise RuntimeError(n+" "+ax)
record["complete"]=True
(dst/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
