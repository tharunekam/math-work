"""Restore the newest contiguous, verified production checkpoint from deltas."""
import hashlib
import json
from pathlib import Path
import tarfile

from production_window_v9 import BASE,DATA,initialize,atomic_json,sha


def main():
    initialize()
    lineage=json.loads((DATA/"lineage.json").read_text())
    last=100000
    trace=lineage["prefix_trace"]
    latest=None
    receipts=[]
    for p in (BASE/"production_v9/deltas").glob("delta_*.json"):
        d=json.loads(p.read_text())
        receipts.append((d["before_entered"],d,p))
    for first,d,p in sorted(receipts,key=lambda row:row[0]):
        if first!=last or d["previous_trace"]!=trace:
            raise RuntimeError(f"Missing or overlapping delta before {p}")
        tar=p.parent/d["archived"]
        if sha(tar)!=d["sha256"]:
            raise RuntimeError(f"Damaged delta {tar}")
        with tarfile.open(tar,"r:gz") as tf:
            b=tf.extractfile("checkpoint.json").read()
            if hashlib.sha256(b).hexdigest()!=d["state_sha256"]:
                raise RuntimeError(f"Wrong checkpoint in {tar}")
            candidate=json.loads(b)
        if (candidate["entered_nodes"]!=d["entered"] or candidate["trace_chain"]!=d["trace"]
                or candidate["config"]["lineage"]!=lineage["config"]["lineage"]):
            raise RuntimeError(f"Wrong provenance in {tar}")
        latest=candidate
        last=d["entered"]
        trace=d["trace"]
    path=DATA/"checkpoint.json"
    current=json.loads(path.read_text())
    if current["entered_nodes"]>last:
        raise RuntimeError("Local pending state is newer than available deltas")
    if current["entered_nodes"]==last:
        if current["trace_chain"]!=trace:
            raise RuntimeError("Local archive and checkpoint disagree")
        print(f"Verified {len(receipts)} deltas through {last} entered nodes")
        return
    if current["current_log_bytes"] or current.get("pending_seal"):
        raise RuntimeError("Recover the local journal before replacing this checkpoint")
    atomic_json(path,latest)
    print(f"Restored {last} entered nodes from {len(receipts)} verified deltas")


if __name__=="__main__":
    main()
