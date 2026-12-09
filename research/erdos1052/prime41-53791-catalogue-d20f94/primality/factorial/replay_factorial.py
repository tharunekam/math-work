#!/usr/bin/env python3
"""Check the 305-prime factorial proof from pinned sources using the stock Lean kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("repo",type=Path,help="math-work checkout containing the two original source commits")
parser.add_argument("intervals",type=Path,help="factorial-intervals.json from the independent calculation")
parser.add_argument("build",type=Path,help="empty build directory")
parser.add_argument("--chunk-log",type=int,default=15,choices=range(8,16))
parser.add_argument("--focused-from",type=int,choices=range(30),help="use smaller stock imports beginning at this interval")
args=parser.parse_args()
if args.focused_from is not None and args.chunk_log != 10:
    parser.error("--focused-from requires --chunk-log 10")
here=Path(__file__).resolve().parent
out=args.build.resolve()
out.mkdir(exist_ok=True,parents=True)
if any(out.iterdir()):
    parser.error("an empty output directory is required")
lean=shutil.which("lean")
kernel=shutil.which("leanchecker")
if not lean or not kernel:
    parser.error("put matching lean and leanchecker on PATH")
version=subprocess.check_output([lean,"--version"],text=True).strip()
if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    parser.error("the pinned Lean 4.33.1 release is required")
old="2a0ec0b82df94306d41d0324bbcd9e2c5cde9a95"
catalogue="4e60186097bb43fc61ea8c2b0c0188821a9df1be"
inputs=[
    ("Repeated41TailOddMultiplier",old,"lemmas","4f32246556ca54069c84c7aef4a4f73da3d03c5e48ce62715cf93e55397ee70d"),
    ("Repeated41TailRows",old,"lemmas","43c438a313915a3bb4c4a406a9d13c23c32132c64bb1e02643007b21dc7cf8b9"),
    ("Support53791CatalogueCore",old,"lemmas","150f6708a2b5a190ca170e1b98a6df8fa75576c67d5af6417e1b4d116e49393e"),
    ("Catalogue53791Exclusion",catalogue,"research/erdos1052/prime41-53791-catalogue-d20f94","98c44bf3cab44c199605cacd0877acef8c121245628be170c77f3aaf8ae6caff")]
sha=lambda b:hashlib.sha256(b).hexdigest()
order=[]
for name,commit,directory,expected in inputs:
    raw=subprocess.check_output(["git","-C",str(args.repo),"show",f"{commit}:{directory}/{name}.lean"])
    if sha(raw)!=expected:
        raise ValueError("input source mismatch: "+name)
    (out/(name+".lean")).write_bytes(raw)
    order.append(name)
commons=["CatalogueFactorialCriterion","CatalogueFactorialBlocks","CatalogueFactorialNumbers","CatalogueFactorialReduction"]
for m in ["CatalogueFactorialCriterion","CatalogueFactorialBlocks","CatalogueFactorialReduction"]:
    shutil.copyfile(here/(m+".lean"),out/(m+".lean"))
subprocess.run([sys.executable,str(here/"generate_factorial_lean.py"),str(args.intervals),str(out),"--chunk-log",str(args.chunk_log)],check=True)
order+=commons
if args.focused_from is None:
    order += [f"CatalogueFactorialInterval{i:02d}" for i in range(30)]
else:
    if args.focused_from > 0:
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run([sys.executable,str(here/"generate_factorial_lean.py"),str(args.intervals),temp],check=True)
            shutil.copyfile(Path(temp)/"CatalogueFactorialInterval00.lean",out/"CatalogueFactorialInterval00.lean")
    subprocess.run([sys.executable,str(here/"focus_factorial.py"),str(out),str(out),"--first",str(args.focused_from)],check=True)
    shutil.copyfile(here/"CatalogueFactorialFastTransfer.lean",out/"CatalogueFactorialFastTransfer.lean")
    order += ["CatalogueFactorialFast","CatalogueFactorialFastTransfer"]
    order += [f"CatalogueFactorialInterval{i:02d}" for i in range(args.focused_from)]
    order += [f"CatalogueFactorialFastData{i:02d}" for i in range(args.focused_from,30)]
order+=["CatalogueFactorialValue","CatalogueFactorialPrimes"]
env=dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS="1",MALLOC_ARENA_MAX="1")
report={"compiler_release":version,"interval_sha256":sha(args.intervals.read_bytes()),"chunk_log":args.chunk_log,"focused_from":args.focused_from,"modules":{}}
for m in order:
    obj=out/(m+".olean")
    row=report["modules"][m]={"source_sha256":sha((out/(m+".lean")).read_bytes())}
    for role,cmd in [("compiler",[lean,"--root=.","-j1","-DElab.async=false","-DwarningAsError=true","-o",obj.name,m+".lean"]),
                    ("independent_checker",[kernel,m])]:
        t=time.monotonic()
        c=subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        row[role]={"exit":c.returncode,"seconds":round(time.monotonic()-t,3),"log_sha256":sha(c.stdout),"output":c.stdout.decode()}
        if c.returncode==0 and role=="compiler":
            row["object_sha256"]=sha(obj.read_bytes())
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
        print(m,role,c.returncode,flush=True)
        if c.returncode:
            raise SystemExit(c.returncode)
