#!/usr/bin/env python3
"""Build one representative's full set of ordinary-kernel decisions in resumable pages."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(arguments, directory, log):
    with log.open("wb") as stream:
        p=subprocess.run(arguments,cwd=directory,stdout=stream,stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(f"{log}: {p.returncode}\n{log.read_text()[-10000:]}")

parser=argparse.ArgumentParser()
parser.add_argument("representative",type=int,choices=range(7))
parser.add_argument("--chunk",type=int,default=128)
parser.add_argument("--size",type=int,default=78125)
args=parser.parse_args()
root=Path.cwd()
assert 0<args.size<=78125 and 0<args.chunk<=78125
prefix=f"F7Row{args.representative}_"
pages=[]
for lo in range(0,args.size,args.chunk):
    count=min(args.chunk,args.size-lo)
    name=prefix+str(lo)
    src=root/f"{name}.lean"
    src.write_text("import DualSevenFinite\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nnamespace Erdos132.SevenResiduePhase\n"+f"theorem {name} : page {args.representative} {lo} {count} = true := by decide +kernel\n#print axioms {name}\nend Erdos132.SevenResiduePhase\n")
    log=root/f"{name}.log"
    run(["lean","-j1","-o",f"{name}.olean",src.name],root,log)
    pages.append(dict(lo=lo,count=count,source=sha(src),stdout=sha(log),kernel_exit=0))
    (root/f"progress-{args.representative}.json").write_text(json.dumps(dict(representative=args.representative,complete_through=lo+count,size=args.size,source_sha256=sha(root/"DualSevenFinite.lean"),pages=pages),indent=2)+"\n")
    if len(pages)%32==0:print(f"graded {lo+count}/{args.size} for row {args.representative}",flush=True)
