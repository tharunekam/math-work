"""Solve the leased hosted portion of W117's 211-case signed original roster."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import zipfile

SOURCE_SHA="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
ROSTER_SHA="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
def formula():
    rows=[[-a,-(a+d),-(a+2*d)] for d in range(1,139) for a in range(1,279-2*d)]
    rows.extend([[a+k*d for k in range(17)] for d in range(1,18) for a in range(1,279-16*d)])
    rows.extend([[-(279-2*d),-(279-d)] for d in range(1,140)])
    rows.extend([[-278],[-277],list(range(262,277))])
    assert len(rows)==21602
    return ("p cnf 278 21602\n"+"".join(" ".join(map(str,r))+" 0\n" for r in rows)).encode()
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("roster",type=Path);parser.add_argument("out",type=Path)
    parser.add_argument("lane",type=int);parser.add_argument("lanes",type=int)
    args=parser.parse_args()
    work=Path(__file__).resolve().parent;os.chdir(work)
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    g=args.roster.resolve().read_bytes()
    assert hashlib.sha256(g).hexdigest()==ROSTER_SHA
    assert len(json.loads(g))==2191
    (work/"roster.json").write_bytes(g)
    original=formula();assert hashlib.sha256(original).hexdigest()==SOURCE_SHA
    (work/"original.cnf").write_bytes(original)
    for src,obj in [("verify_source.c","verify-source"),("ranked_original.c","ranked-c")]:
        subprocess.run(["cc","-O3","-std=c11","-Wall","-Wextra",src,"-o",obj],check=True)
    schedule=json.loads((work/"allocations.json").read_text())
    assert not set(schedule["hosted"])&set(schedule["local"])
    ids=schedule["hosted"][args.lane::args.lanes];path=work/"hosted-lane.json"
    path.write_text(json.dumps(ids))
    subprocess.run(["node","--expose-gc","--max-old-space-size=180","plans.cjs"],env={**os.environ,"W117_IDS":str(path)},check=True)
    source=out/"working";source.mkdir(exist_ok=True)
    archive=out/"checked";archive.mkdir(exist_ok=True)
    start=time.monotonic();runs=[]
    for key in ids:
        if time.monotonic()-start>4*3600:break
        sel=work/"one-case.json";sel.write_text(json.dumps([key]))
        subprocess.run([sys.executable,"broad_driver.py","--ids",str(sel),"--lane","0","--lanes","1","--out",str(source)],check=True)
        from collect import collect, packed
        root=source/str(key)
        s=json.loads((root/"summary.json").read_text())
        if s["complete"]:
            collect(root,archive)
            receipt=json.loads((archive/(str(key)+".receipt.json")).read_text())
        else:
            members={"summary.json":(root/"summary.json").read_bytes()}
            for child in s["children"]:
                if child["status"]=="source_replayed":
                    pick=child["pick"];data=(root/str(pick)/"original.u16.gz").read_bytes()
                    assert hashlib.sha256(data).hexdigest()==child["gzip_sha256"]
                    members[str(pick)+".u16.gz"]=data
            part=archive/(str(key)+".partial.zip");packed(part,members)
            receipt={"id":key,"native_complete":False,"verified_children":len(members)-1,"total_children":len(s["children"]),"sha256":hashlib.sha256(part.read_bytes()).hexdigest(),"bytes":part.stat().st_size}
        runs.append(receipt)
        (archive/"progress.json").write_text(json.dumps({"input_ids":ids,"processed":runs,"unprocessed":ids[len(runs):],"source_sha256":SOURCE_SHA,"roster_sha256":ROSTER_SHA,"source_head":os.environ.get("GITHUB_SHA"),"whole_H4_proved":False},indent=2)+"\n")
        print("W117_REPLAYED",json.dumps(receipt),flush=True)
        # This case is fully retained in its checked or partial ZIP before proceeding.
        shutil.rmtree(root)
if __name__=="__main__":main()
