"""Check the forest-733 trace in bounded Lean kernel invocations and audit the imported result.

Pass the official Lean v4.33.1 executable, a directory containing the five SignedJoinTrace
dependency modules, the trace source, an output directory, and an optional matching cache.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

GIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DEPENDENCIES = {
    "TranslatedPlaneConflict": ("b689f4b667505e66ab63eb7caecb8b60f92f88501c1e528b86f5cb92b6c21ad3","db85d30d96819aa95a83213bfa3140a47c5e8114647cbdf49199e880b19d9b9a"),
    "ConditionalIntersectionLines": ("c1ef537bb7c3202f5ae5ecd4ad5895d024a7e9b188552af0831604b1c45e52d2","4c615a9fc7931631f5b14d24e435286aa562f64c347632a795c57a7f1adc04a6"),
    "SignedThirdExclusion": ("be8cbf32ac8d3c03e0a9a2f8e1cc6dbc7cf7a80fa5abdb405570974b613c024c","f831705a802e640a56fc76de67194087d0f2e753d811f048b7b5c10a2f7d9db6"),
    "Primary1660SignedObstruction": ("a09902a49add0851528ec37425e639fdb382a2efa80406fa3e7f21fcbdb40c56","7f4a80fab58e1c33be083f1ddba37a643775ac6ab50c3447f3e6238d3416d503"),
    "SignedJoinTrace": ("614be00a66fd3132c274184cc28c534ad64d341eb51c020878eb16c7cdb837d7","630012e419633128d0461eb47395fba8dbf0df6da1bcc75c8b9b97b5a56a0f3d"),
}
DECLARATION = "W102.NativeForest733.signed112_1129_and_1052_89_exclude_short733"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check(ok, message):
    if not ok:
        raise ValueError(message)

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("lean", type=Path)
p.add_argument("dependencies", type=Path)
p.add_argument("source", type=Path)
p.add_argument("work", type=Path)
p.add_argument("--checked-oleans", type=Path)
args = p.parse_args()
wd = args.work.resolve()
wd.mkdir(parents=True, exist_ok=True)
exe = args.lean.resolve()
version = subprocess.check_output([str(exe), "--version"], text=True)
check("4.33.1" in version and GIT in version, "wrong compiler")
source = args.source.read_text()
check(not re.search(r"\b(sorry|admit|sorryAx)\b|^\s*(private\s+)?axiom\s+", source, re.M), "incomplete source")
receipt = dict(lean_version=version.strip(), source_sha256=sha(source.encode()),
               dependencies={}, commands=[], declaration=DECLARATION)
env = {**os.environ, "LEAN_PATH":str(wd), "MALLOC_ARENA_MAX":"1",
       "LEAN_NUM_THREADS":"1", "MIMALLOC_PURGE_DELAY":"0"}
def run(name, audit=False):
    src = wd / (name + ".lean")
    out = wd / (name + ".olean")
    argv = ["-DElab.async=false","-j1","-M",os.environ.get("W102_LEAN_MB", "520"),"-R","."]
    if not audit:
        argv += ["-o",out.name]
    argv += [src.name]
    checkfile = wd / (name + ".checked.json")
    source_key = sha(src.read_bytes())
    if checkfile.exists() and out.exists() and not audit:
        saved = json.loads(checkfile.read_text())
        if saved.get("source_sha256") == source_key and saved.get("chain_sha256") == sha(json.dumps(receipt["commands"],sort_keys=True).encode()) and saved.get("olean_sha256") == sha(out.read_bytes()):
            receipt["commands"].append(saved)
            print(f"{name} checked from verified prefix", flush=True)
            return
    q = subprocess.run([str(exe), *argv], cwd=wd, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    rec = dict(command=["lean", *argv], source_sha256=sha(src.read_bytes()),
               stdout=q.stdout, exit_status=q.returncode)
    rec["chain_sha256"] = sha(json.dumps(receipt["commands"],sort_keys=True).encode())
    receipt["commands"].append(rec)
    if q.returncode:
        print(q.stdout, flush=True)
        raise SystemExit(f"{name}: exit {q.returncode}")
    if not audit:
        rec["olean_sha256"] = sha(out.read_bytes())
    if name in ("NativeForest733","NativeForest733Import"):
        check(q.stdout.strip() == f"'{DECLARATION}' depends on axioms: [propext, Quot.sound]", "unexpected axioms")
    checkfile.write_text(json.dumps(rec)+"\n")
    print(f"{name} checked", flush=True)

for dep, (src_digest,obj_digest) in DEPENDENCIES.items():
    data=(args.dependencies/(dep+".lean")).read_bytes()
    check(sha(data)==src_digest,dep+" source")
    (wd/(dep+".lean")).write_bytes(data)
    if args.checked_oleans:
        obj=(args.checked_oleans/(dep+".olean")).read_bytes()
        check(sha(obj)==obj_digest,dep+" object")
        (wd/(dep+".olean")).write_bytes(obj)
    else:
        run(dep)
    receipt["dependencies"][dep]=dict(source_sha256=src_digest,olean_sha256=sha((wd/(dep+".olean")).read_bytes()))

sections = re.split(r"^-- Checkpoint (\w+)\n", source, flags=re.M)
check(sections[0].strip()=="import SignedJoinTrace", "unexpected import")
expected=[*(f"NativeForest733Part{k}" for k in range(25)),"NativeForest733Distinct","NativeForest733"]
check(sections[1::2]==expected, "wrong section order")
prior="SignedJoinTrace"
for mod,body in zip(sections[1::2],sections[2::2]):
    (wd/(mod+".lean")).write_text(f"import {prior}\n\n"+body.strip()+"\n")
    run(mod)
    prior=mod
(wd/"NativeForest733Import.lean").write_text(f"import {prior}\n#print axioms {DECLARATION}\n")
run("NativeForest733Import",True)
receipt["axioms"]=["propext","Quot.sound"]
(wd/"verified-kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
