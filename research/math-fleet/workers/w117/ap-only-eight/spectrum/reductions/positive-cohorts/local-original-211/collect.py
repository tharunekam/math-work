import argparse
import gzip
import hashlib
import json
import shutil
import zipfile
from pathlib import Path
from broad_driver import positive, rows, SOURCE, verify
BASE=Path(__file__).resolve().parent
def digest(data):
    return hashlib.sha256(data).hexdigest()
def packed(path,members):
    temp=path.with_suffix(".tmp")
    with zipfile.ZipFile(temp,"w",compression=zipfile.ZIP_STORED) as out:
        for name,data in sorted(members.items()):
            entry=zipfile.ZipInfo(name,(1980,1,1,0,0,0));entry.compress_type=zipfile.ZIP_STORED
            out.writestr(entry,data)
    temp.replace(path)
def collect(case,store):
    if not (case/"summary.json").is_file():return
    s=json.loads((case/"summary.json").read_text())
    if not s["complete"]:return
    canonical=s["id"]
    if (store/(str(canonical)+".receipt.json")).is_file():return
    roster=json.loads((BASE/"roster.json").read_text())
    assert s["guard"]==roster[canonical]
    kids=s["children"];order=s["order"]
    assert len(kids)==len(order)==len(set(order))
    assert s["source_sha256"]==digest(SOURCE.read_bytes())
    assert all(x in rows[s["source_row"]-1] for x in order)
    assert all(c["seed"]==s["guard"]+[-v for v in order[:i]]+[v] for i,(v,c) in enumerate(zip(order,kids)))
    db=rows+[[-v for v in c["seed"]] for c in kids]
    positive(db,s["guard"],s["join"])
    members={"summary.json":(case/"summary.json").read_bytes()}
    for choice,c in zip(order,kids):
        path=case/str(choice)/"original.u16.gz";data=path.read_bytes();raw=gzip.decompress(data)
        assert c["status"]=="source_replayed" and c["gzip_sha256"]==digest(data) and c["raw_sha256"]==digest(raw)
        assert verify(raw,c["seed"])==c["replay"]
        members[str(choice)+".u16.gz"]=data
    dest=store/(str(canonical)+".zip");packed(dest,members)
    raw=dest.read_bytes()
    receipt={"id":canonical,"guard":s["guard"],"native_complete":True,"ordinary_lean":False,"whole_H4_proved":False,"sha256":digest(raw),"bytes":len(raw),"original_words":sum(c["replay"]["nodes"] for c in kids),"conflicts":sum(c["replay"]["conflicts"] for c in kids),"children":len(kids),"source_sha256":s["source_sha256"],"source_row":s["source_row"],"join_hints":s["join"],"roster_source":"0e7a7e9533adba39912e029481cc1165fa9cf616:research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/regional-first-four/canonical-roster.json"}
    (store/(str(canonical)+".receipt.json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(canonical,receipt["original_words"],receipt["sha256"],flush=True)
if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("source",type=Path);parser.add_argument("archives",type=Path)
    args=parser.parse_args();args.archives.mkdir(exist_ok=True,parents=True)
    for case in sorted(args.source.iterdir()):
        if case.is_dir():collect(case,args.archives)
