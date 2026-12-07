"""Archive the exact local sources and accepted checker receipts for a theorem's dependency tree."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("folder",type=Path)
parser.add_argument("out",type=Path)
parser.add_argument("theorems",nargs="+")
options=parser.parse_args()
root=options.folder
sources={}
receipts={}
def collect(name):
    if name in sources: return
    code=(root/(name+".lean")).read_bytes()
    digest=hashlib.sha256(code).hexdigest()
    receipt=json.loads((root/(name+".json")).read_text())
    assert receipt["exit"]==0 and receipt["source_sha256"]==digest and "sorryAx" not in receipt["log"]
    assert not re.search(rb'(?m)^\s*(?:axiom|sorry|admit)\b',code)
    for m in re.findall(rb'(?m)^(?:public )?import ([\w.]+)',code):
        dep=m.decode()
        if (root/(dep+".lean")).exists():collect(dep)
    sources[name]=code
    receipts[name]=receipt
for n in options.theorems:collect(n)
manifest=json.dumps(dict(targets=options.theorems,modules=list(sources),receipts=receipts),indent=2).encode()+b"\n"
def store(t,path,data):
    member=tarfile.TarInfo(path)
    member.mode=0o644
    member.size=len(data)
    t.addfile(member,io.BytesIO(data))
with options.out.open("wb") as raw,gzip.GzipFile(fileobj=raw,mode="wb",filename="",mtime=0) as gz:
    with tarfile.open(fileobj=gz,mode="w|") as tar:
        store(tar,"manifest.json",manifest)
        for n,v in sources.items():store(tar,n+".lean",v)
result=dict(modules=len(sources),targets=options.theorems,archive_sha256=hashlib.sha256(options.out.read_bytes()).hexdigest(),bytes=options.out.stat().st_size,terminal_receipts=[receipts[n] for n in options.theorems])
print(json.dumps(result,indent=2))
