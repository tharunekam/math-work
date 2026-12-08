"""Store each exact observer once and stream only the records for a small field batch."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
import argparse
import json
import sys

def pack(target):
    with ZipFile(target,"w",compression=ZIP_DEFLATED,compresslevel=3) as archive:
        seen=set()
        for line in sys.stdin.buffer:
            row=json.loads(line)
            i=row["id"]
            assert i not in seen
            seen.add(i)
            archive.writestr(str(i),line)

def select(source,target,first,end):
    data=json.loads(Path(source).read_text())
    data["supports"]=data["supports"][first:end]
    Path(target).write_text(json.dumps(data,separators=(",",":"))+"\n")

def emit(archive,subset):
    rows=json.loads(Path(subset).read_text())["supports"]
    ids=sorted({i for s in rows for i in s["ids"]})
    with ZipFile(archive) as z:
        for i in ids:
            sys.stdout.buffer.write(z.read(str(i)))

def join(source,parts,step,target):
    d=json.loads(Path(source).read_text())
    out=[]
    for i in range(0,len(d["supports"]),step):
        q=json.loads((Path(parts)/f"{i}.json").read_text())
        assert q["chart"]==d["chart"] and q["words"]==d["words"]
        out+=q["results"]
    assert [s["phasePolynomial"] for s in d["supports"]]==[r["phasePolynomial"] for r in out]
    Path(target).write_text(json.dumps(dict(chart=d["chart"],words=d["words"],results=out),separators=(",",":"))+"\n")

if __name__=="__main__":
    op,*args=sys.argv[1:]
    if op=="pack": pack(*args)
    elif op=="select": select(args[0],args[1],int(args[2]),int(args[3]))
    elif op=="emit": emit(*args)
    elif op=="join": join(args[0],args[1],int(args[2]),args[3])
    else: raise ValueError(op)
