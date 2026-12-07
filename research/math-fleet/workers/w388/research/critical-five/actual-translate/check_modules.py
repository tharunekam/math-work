"""Run all generated modules serially, recording each independent kernel verdict."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

d=Path(sys.argv[1]).resolve()
obj=Path(sys.argv[2]).resolve()
obj.mkdir(parents=True,exist_ok=True)
lean=os.environ["W388_LEAN"]
env=dict(os.environ,LEAN_PATH=str(obj)+os.pathsep+os.environ["LEAN_PATH"])
seen={}
for name in json.loads((d/"order.json").read_text()):
    source=d/(name+".lean")
    binary=obj/(name+".olean")
    log=d/(name+".log")
    receipt=d/(name+".receipt.json")
    src_hash=hashlib.sha256(source.read_bytes()).hexdigest()
    if receipt.is_file() and binary.exists():
        prev=json.loads(receipt.read_text())
        if prev["exit"]==0 and prev["sha256"]==src_hash and prev["object"]==hashlib.sha256(binary.read_bytes()).hexdigest():
            seen[name]=prev
            continue
    cmd=[lean,"-j1","-DElab.async=false","-DwarningAsError=true","--json","-o",str(binary),source.name]
    t=time.monotonic()
    with log.open("wb") as f:
        status=subprocess.run(cmd,cwd=d,env=env,stdout=f,stderr=subprocess.STDOUT).returncode
    raw=log.read_text()
    proofs={}
    if status==0:
        for line in raw.splitlines():
            record=json.loads(line)
            assert record["severity"]=="information",record
            message=record["data"]
            m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",message)
            if m: axioms=sorted(x.strip() for x in m[2].split(","))
            else:
                m=re.fullmatch(r"'([^']+)' does not depend on any axioms",message)
                assert m,message
                axioms=[]
            assert set(axioms)<={"propext","Quot.sound","Classical.choice"}
            proofs[m[1]]=axioms
        assert bool(proofs)==(name!="W388Origin"),name
    row={"command":cmd,"exit":status,"seconds":time.monotonic()-t,"sha256":src_hash,"stdout":raw,"proofs":proofs}
    if status==0:row["object"]=hashlib.sha256(binary.read_bytes()).hexdigest()
    receipt.write_text(json.dumps(row,indent=2)+"\n")
    print(f"{name} exit={status}, seconds={row['seconds']:.2f}, declarations={list(proofs)}",flush=True)
    if status:
        print(raw[:3000],flush=True)
        raise SystemExit(1)
    seen[name]=row
ver=subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in ver
(d/"joined-receipt.json").write_text(json.dumps({"status":"ACCEPTED","compiler":ver,"modules":seen},indent=2)+"\n")
