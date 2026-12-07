"""Rebuild the tables from their primary data and run ordinary Lean on all 50 modules."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ws = Path(os.environ["GITHUB_WORKSPACE"])
src = Path(__file__).resolve().parent
deck = ws / "primary" / "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/five-colour/hereditary/two-anchors/reconstruction/sorted-deck-10-through-13.json"
build = Path(os.environ["RUNNER_TEMP"]) / "singleton-build"
regen = Path(os.environ["RUNNER_TEMP"]) / "singleton-regenerated"
out = ws / "singleton-receipt"
for directory in [build, regen, out]:
    directory.mkdir(parents=True, exist_ok=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def revision(path):
    return subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()

version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert revision(ws/"primary") == "df0f4e7828def32bc46b2cc6444ed570bd889cfe"
primary_bytes = deck.read_bytes().replace(b"\r\n",b"\n")
assert hashlib.sha256(primary_bytes).hexdigest() == "12fce913b52779c5ce843586ebb4b8e3d138ce76efd13f6a37f35b9c83fe666c"
normalized = build/"sorted-deck-10-through-13.json"
normalized.write_bytes(primary_bytes)
subprocess.run(["node",str(src/"emit-singleton-pages.mjs"),str(normalized),str(regen)],check=True)
files = sorted(regen.glob("*.lean"))
assert len(files)==49
for f in files:
    published = src/"lean"/f.name
    assert f.read_text(encoding="utf-8")==published.read_text(encoding="utf-8"), f.name
    shutil.copyfile(published,build/f.name)
shutil.copyfile(src/"TwelveSingletonCore.lean",build/"TwelveSingletonCore.lean")
receipt = {"head":revision(ws/"evidence"),"input_head":revision(ws/"primary"),
           "input_sha256":digest(normalized),"lean":version,"platform":sys.platform,"modules":{}}
allowed = {"propext","Quot.sound","Classical.choice"}
env = dict(os.environ, LEAN_PATH=str(build))

def check(name):
    lean = build/(name+".lean")
    command = ["lean","-j1","-o",name+".olean",name+".lean"]
    run = subprocess.run(command,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = run.stdout.decode("utf-8",errors="replace")
    (out/(name+".log")).write_text(log,encoding="utf-8")
    source = lean.read_text(encoding="utf-8")
    wanted = re.findall(r"^#print axioms ([\w.]+)",source,re.M)
    audits = {k:[a.strip() for a in v.split(",") if a.strip()] for k,v in
              re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.M)}
    audits.update((k,[]) for k in re.findall(r"^'([^']+)' does not depend on any axioms",log,re.M))
    ok = run.returncode==0 and wanted and set(wanted)==set(audits) and all(set(v)<=allowed for v in audits.values())
    ok = bool(ok and not re.search(r"\b(sorryAx|sorry|admit|axiom|native_decide)\b",source)
              and "sorryAx" not in log and "declaration uses" not in log)
    return name,dict(command=command,sha256=digest(lean),exit=run.returncode,axioms=audits,passed=ok),log

def stage(names):
    with ThreadPoolExecutor(max_workers=min(3,len(names))) as pool:
        results = list(pool.map(check,names))
    for name,body,log in results:
        receipt["modules"][name]=body
        print(f"--- {name} ---\n{log}\nexit={body['exit']}",flush=True)
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    if not all(record["passed"] for _,record,_ in results):
        raise SystemExit(1)

stage(["TwelveSingletonCore"])
stage(["TwelveSingletonInputs"])
stage([f"TwelveSingletonBuckets{i:02d}" for i in range(30)])
stage(["TwelveSingletonIndex"])
stage([f"TwelveSingletonForward{i:02d}" for i in range(16)])
stage(["TwelveSingletonComplete"])
