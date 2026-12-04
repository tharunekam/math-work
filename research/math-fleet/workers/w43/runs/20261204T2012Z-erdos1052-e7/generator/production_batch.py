"""Run one disk-guarded continuation and snapshot only newly sealed chunks."""
import argparse
from datetime import datetime,timezone
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tarfile
import time

from production_window_v9 import BASE,DATA,initialize,atomic_json,sha

DELTAS = BASE/"production_v9/deltas"
FLOOR = 100 * 1024**2


def free():
    stats=os.statvfs(BASE)
    return stats.f_bavail*stats.f_frsize


def archive_delta(before,cp,elapsed,stopped):
    chunks=cp["sealed_chunks"][len(before["sealed_chunks"]):]
    raw_files=[DATA/"chunks"/entry["file"] for entry in chunks]
    if not chunks:
        return None
    DESCRIPTOR="checkpoint.json"
    last=cp["entered_nodes"]
    first=before["entered_nodes"]
    stem=f"delta_{first}_{last}"
    tarpath=DELTAS/(stem+".tar.gz")
    manifest=DELTAS/(stem+".json")
    if tarpath.exists() or manifest.exists():
        raise FileExistsError(stem)
    milestones=[]
    for path,entry in zip(raw_files,chunks):
        assert sha(path)==entry["sha256"]
        for line in path.open():
            row=json.loads(line)
            if row["subtree_nodes"]>=5000 or row["id"] in (38391,4,3,2,1,0):
                milestones.append({k:row[k] for k in ("id","parent","incoming_prime","subtree_nodes","height")})
    with tarfile.open(tarpath,"w:gz",compresslevel=5) as tf:
        tf.add(DATA/"checkpoint.json",arcname=DESCRIPTOR)
        for path in raw_files:
            tf.add(path,arcname="chunks/"+path.name)
    with tarfile.open(tarpath,"r:gz") as tf:
        expected={DESCRIPTOR:sha(DATA/"checkpoint.json"),**{"chunks/"+e["file"]:e["sha256"] for e in chunks}}
        for member in tf:
            assert hashlib.sha256(tf.extractfile(member).read()).hexdigest()==expected.pop(member.name)
        assert not expected
    frames=cp["frames"]
    receipt={"source_manifest_sha256":cp["config"]["lineage"]["parent_manifest"],
             "lineage":cp["config"]["lineage"],"config_sources":cp["config"]["source"],
             "archived":tarpath.name,"sha256":sha(tarpath),"bytes":tarpath.stat().st_size,
             "state_sha256":sha(DATA/"checkpoint.json"),"before_entered":first,"entered":last,
             "closed":cp["closed_nodes"],"delta_closed":cp["closed_nodes"]-before["closed_nodes"],
             "previous_trace":before["trace_chain"],"trace":cp["trace_chain"],
             "status":cp["status"],"root_result":cp["root_result"],"seconds":elapsed,
             "disk_guard_stop":stopped,"free_bytes":free(),"chunk_first":chunks[0]["file"],
             "chunk_last":chunks[-1]["file"],"chunk_count":len(chunks),
             "frames":len(frames),"pending_prime_path":[f["incoming_prime"] for f in frames[1:]],
             "root_completed_children":len(frames[0]["children"]) if frames else None,
             "largest_new_subtrees":sorted(milestones,key=lambda r:-r["subtree_nodes"])[:10]}
    atomic_json(manifest,receipt)
    # Every raw member has been recovered byte-for-byte from the delta archive.
    # Earlier sealed chunks are addressed by their own durable prefix/deltas.
    for path in raw_files:
        path.unlink()
    return receipt


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--to",type=int,required=True)
    args=parser.parse_args()
    initialize()
    before=json.loads((DATA/"checkpoint.json").read_text())
    if free()<=FLOOR or before["entered_nodes"]>=args.to or before["root_result"] is not None:
        print(json.dumps({"status":"idle","free_bytes":free(),"entered_nodes":before["entered_nodes"]}))
        return
    DELTAS.mkdir(parents=True,exist_ok=True)
    start=time.monotonic()
    proc=subprocess.Popen([sys.executable,str(BASE/"production_window_v9.py"),"--nodes",
        str(args.to-before["entered_nodes"]),"--seconds","48"],stdout=subprocess.DEVNULL)
    guard=False
    while proc.poll() is None:
        if free()<=FLOOR and not guard:
            proc.send_signal(signal.SIGTERM)
            guard=True
        time.sleep(0.25)
    if proc.returncode:
        raise RuntimeError(f"Continuation exit {proc.returncode}")
    cp=json.loads((DATA/"checkpoint.json").read_text())
    receipt=archive_delta(before,cp,time.monotonic()-start,guard)
    print(json.dumps(receipt,indent=2),flush=True)


if __name__=="__main__":
    main()
