"""Resume an explicitly bounded subset of the 224 remaining untested host pairs."""
import argparse
import base64
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import zlib

p=argparse.ArgumentParser()
p.add_argument("projector",type=Path); p.add_argument("geometry45",type=Path)
p.add_argument("restored",type=Path); p.add_argument("short_domain",type=Path)
p.add_argument("checkpoints",type=Path); p.add_argument("--begin",type=int,required=True)
p.add_argument("--end",type=int,required=True)
a=p.parse_args()
source=json.loads((a.short_domain/"signed850-complete-double-pencil.json").read_text())
raw=zlib.decompress(base64.b64decode(source["rows_zlib_base64"]))
assert hashlib.sha256(raw).hexdigest()=="268906b0a26b1a9b1d270db4359f42030176a2393d04a0b233093aed57c8b1ff"
rows=json.loads(raw); multiplicity=Counter(row["t850"] for row in rows)
domain=sorted(i for i,_ in source["bounded_passes"] if multiplicity[rows[i]["t850"]]!=1)
assert len(domain)==224 and 0<=a.begin<=a.end<=len(domain)
assert hashlib.sha256(a.geometry45.read_bytes()).hexdigest()=="027f47481fc32adb7073733ff0e740df1432c302a331fbac08e132672e04a323"
a.checkpoints.mkdir(parents=True,exist_ok=True)
for position in range(a.begin,a.end):
    i=domain[position]; table=rows[i]; k=table["prior"]
    dest=a.checkpoints/f"{position:03d}-row-{i:03d}.json"
    if dest.exists():
        r=json.loads(dest.read_bytes())
        assert r["position"]==position and r["row"]==i and r["case"]==table
        assert r["output"][-1].split()[0] in ("consistent","conflict")
        continue
    with tempfile.TemporaryDirectory(dir=a.checkpoints) as tmp:
        tmp=Path(tmp); h=tmp/"second.tsv"; flags=tmp/"flags.bin"
        h.write_text("".join(f"{d} {s}\n" for d,s in table["table"]))
        cmd=[a.projector.resolve(),a.geometry45,a.restored/f"classes-{k}.bin",a.restored/f"flags-{k}.bin",a.restored/f"first-{k}.tsv",h,flags]
        proc=subprocess.run(cmd,check=True,capture_output=True,text=True)
        output=proc.stdout.splitlines()
        record=dict(position=position,row=i,case=table,output=output)
        if output[-1].startswith("consistent "):
            record["physical_sha256"]=hashlib.sha256(flags.read_bytes()).hexdigest()
        else:
            assert output[-1].startswith("conflict ")
        stage=tmp/"receipt.json";stage.write_text(json.dumps(record,separators=(",",":"))+"\n");stage.replace(dest)
        print(position,i,table["t850"],output[-1].split()[0],flush=True)
