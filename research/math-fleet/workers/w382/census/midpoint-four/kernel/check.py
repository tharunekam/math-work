"""Compile every dependency of the four-midpoint classification with ordinary Lean."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import threading

here = Path(__file__).resolve().parent
census = here.parents[1]
build = Path(os.environ["RUNNER_TEMP"])/"right-rank22-catalogue"
build.mkdir(exist_ok=True)
receipt = here/"receipt"
receipt.mkdir(exist_ok=True)
sources = {p.stem:p for p in (census/"midpoint-three/lean").glob("*.lean")}
sources.update({p.stem:p for p in here.glob("*.lean")})
sources["Sparse33Logic"] = census/"sparse-midpoint/Sparse33Logic.lean"
seen = {}
lock = threading.Lock()
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
standard = {"propext","Classical.choice","Quot.sound"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def compile(name):
    path = sources[name]
    text = path.read_text()
    if re.search(r"\b(sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*(?:unsafe|axiom)\s",text,re.M):
        raise RuntimeError(name+" has a prohibited declaration")
    shutil.copyfile(path,build/(name+".lean"))
    cmd = ["lean","-j1","-s","262144","-DwarningAsError=true","-o",name+".olean",name+".lean"]
    proc = subprocess.run(cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = receipt/(name+".log");log.write_bytes(proc.stdout)
    output = proc.stdout.decode()
    if proc.returncode or re.search(r"(?m)\b(error|warning):|sorryAx",output):
        raise RuntimeError(f"{name} exit {proc.returncode}: {output[:9000]}")
    names = re.findall(r"^#print axioms (\w+)\s*$",text,re.M)
    used = {}
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",output):
        axioms=sorted(a.strip() for a in (m[2] or "").split(",") if a.strip())
        if set(axioms)-standard:raise RuntimeError(f"{m[1]} uses {axioms}")
        used[m[1].rsplit(".",1)[-1]]=axioms
    if set(names)!=set(used):raise RuntimeError(f"{name}: {names} vs {used}")
    result={"command":cmd,"exit_status":0,"source_sha256":digest(path),"stdout_sha256":digest(log),
            "olean_sha256":digest(build/(name+".olean")),"axioms":used}
    with lock:
        seen[name]=result
        save()
        print(name+" passed the ordinary kernel",flush=True)

def save():
    target=receipt/"index.json"
    temp=receipt/"index.tmp"
    temp.write_text(json.dumps({"version":version,"worker":os.environ["GITHUB_SHA"],
                               "run":os.environ["GITHUB_RUN_ID"],"modules":seen},indent=2)+"\n")
    temp.replace(target)

def batch(names):
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(compile,sorted(names,key=lambda n:sources[n].stat().st_size,reverse=True)))

for name in ["Sparse33Logic","SparseEighteenBase","FourRankBase"]:compile(name)
batch([n for n in sources if re.fullmatch(r"(?:ExpandTo22|BoardWith22)\d+",n)]+["FourRankWinners"])
for name in ["AllExpandTo22","AllBoardsWith22"]:compile(name)
print("All 1,070 suffix transitions and 286 opposite-half witnesses are checked.",flush=True)
batch([n for n in sources if re.fullmatch(r"SuffixRank18Part\d+",n)])
compile("SuffixRank18")
compile("FourMidpointRank22")
print("W382_RANK22_FINAL "+json.dumps(seen["FourMidpointRank22"]),flush=True)
