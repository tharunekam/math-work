"""Compile every dependency of the multiplicities of crossing progressions with ordinary Lean."""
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
census = here.parents[3]/"census"
build = Path(os.environ["RUNNER_TEMP"])/"mutual21-fractional"
build.mkdir(exist_ok=True)
receipt = here/"receipt"
receipt.mkdir(exist_ok=True)
sources = {p.stem:p for p in here.parents[1].glob("*.lean")}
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

import sys
mode = sys.argv[1]
if mode == "packing":
    compile("Sparse33Logic")
    compile("Mutual21Geometry")
    compile("FiniteWeakDuality")
    compile("CrossingWeights")
    print("W382_DUAL_PACKING "+json.dumps(seen["CrossingWeights"]),flush=True)
elif mode == "optimum":
    import zipfile
    spec=json.loads((here/"parent-receipts.json").read_bytes())
    for key,required in [("multiplicities","Mutual21Multiplicity"),("packing","CrossingWeights")]:
        row=spec[key]
        raw=build/(key+".zip")
        with raw.open("wb") as sink:
            subprocess.run(["gh","api","repos/tharunekam/math-work/actions/artifacts/"+str(row["id"])+"/zip"],stdout=sink,check=True)
        assert digest(raw)==row["sha256"]
        with zipfile.ZipFile(raw) as z:
            assert z.testzip() is None
            indexes=[n for n in z.namelist() if n.endswith("receipt/index.json")]
            assert len(indexes)==1
            index=json.loads(z.read(indexes[0]))
            assert index["worker"]==row["worker"] and str(index["run"])==str(row["run"]) and index["version"]==version
            assert required in index["modules"]
            objects={Path(m).stem:m for m in z.namelist() if m.endswith(".olean")}
            for n,rec in index["modules"].items():
                assert rec["exit_status"]==0 and digest(sources[n])==rec["source_sha256"]
                data=z.read(objects[n])
                assert hashlib.sha256(data).hexdigest()==rec["olean_sha256"]
                dst=build/(n+".olean")
                if dst.is_file():assert dst.read_bytes()==data
                dst.write_bytes(data)
        raw.unlink()
    names=[n for n in sources if re.fullmatch(r"CrossingPrice\d\d",n)]
    assert len(names)==47
    batch(names)
    compile("CrossingOptimal")
    print("W382_FRACTIONAL_OPTIMUM "+json.dumps(seen["CrossingOptimal"]),flush=True)
else:
    raise ValueError(mode)
