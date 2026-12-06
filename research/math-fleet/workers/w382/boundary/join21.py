"""Require disjoint full coverage of all corpus indices and rehash every proof node."""
import hashlib
import json
import os
from pathlib import Path
import struct
import sys

def load_shard(path):
    rec=json.loads(path.read_bytes())
    assert rec["head"]==os.environ["GITHUB_SHA"] and rec["completed_shard"] and rec["exit_status"]==0
    digest=hashlib.sha256()
    cases=nodes=0
    for tape in sorted(path.parent.glob("terminal-*.jsonl"),key=lambda p:int(p.stem.split("-")[-1])):
        for line in tape.read_bytes().splitlines():
            left,q,mask,need,tree=json.loads(line)
            assert left.bit_count()==21 and need+q.bit_count()==20 and tree[-1][0]==mask
            for value in [left,q,mask,need,len(tree)]:
                digest.update(struct.pack("<Q",value))
            for node in tree:
                digest.update(struct.pack("<Q",len(node)))
                digest.update(struct.pack("<"+"Q"*len(node),*node))
            cases+=1
            nodes+=len(tree)
    assert digest.hexdigest()==rec["certificate_sha256"]
    assert cases==rec["terminal_cases"]==rec["filter"]["exact_capacity_sufficient"] and nodes==rec["geometric_nodes"]
    return rec

parts=sorted(map(load_shard,Path(sys.argv[1]).glob("*/receipt.json")),key=lambda r:r["part"])
assert [r["part"] for r in parts]==list(range(32)) and parts[0]["first"]==0 and parts[-1]["stop"]==8281508
assert all(a["stop"]==b["first"] for a,b in zip(parts,parts[1:]))
assert all(r["stop"]-r["first"]==r["filter"]["full_left_words"] for r in parts)
totals={k:sum(r["filter"][k] for r in parts) for k in parts[0]["filter"] if k not in ("left_population","right_threshold")}
record={"source_head":os.environ["GITHUB_SHA"],"original_sites":90,"left_population":21,"right_threshold":20,
    "filter":totals,"geometric_nodes":sum(r["geometric_nodes"] for r in parts),"range_receipts":parts,
    "ordinary_lean_verified":False,"exit_status":0}
Path(sys.argv[2]).write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(totals))
