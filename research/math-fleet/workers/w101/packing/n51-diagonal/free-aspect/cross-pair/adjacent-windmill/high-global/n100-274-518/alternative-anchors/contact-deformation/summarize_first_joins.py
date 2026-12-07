"""Reconcile all four first 1,550 annotated square searches against every small-square owner."""
import argparse
import gzip
import json
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument("directory", type=Path)
parser.add_argument("output", type=Path)
args=parser.parse_args()
kinds={518:("augmented-join",1672,28347),530:("augmented-join",11109,27663),562:("join",14008,27148),574:("augmented-join",3821,28175)}
out={};all_files=[]
for side,(prefix,total,n) in kinds.items():
    possible=[]
    for path in args.directory.glob(f"{prefix}-{side}-all-0000-1550-owners*.json"):
        r=json.loads(path.read_bytes())
        assert r["sourceRange"]==[0,1550] and r["totalOwners"]==total and r["distinctPanelMultisets"]==n
        possible.append((r["ownerOffset"],r["ownerOffset"]+r["anchors"],path.name,r))
    chosen=[];lo=0
    while lo<total:
        fitting=[row for row in possible if row[0]==lo]
        assert fitting,(side,lo)
        row=max(fitting,key=lambda r:r[1]);chosen.append(row);lo=row[1]
    assert lo==total
    counts={k:sum(r[3][k] for r in chosen) for k in ["availableMultisetPairs","forcedCollision","allRawCoveredPairs","searchNodes"]}
    counts.update({"anchors":total,"geometries":n,"joined":total*n,"capped":sum(len(r[3]["capped"]) for r in chosen),"witnesses":sum(len(r[3]["witnesses"]) for r in chosen)})
    assert counts["witnesses"]==counts["capped"]==0
    all_files.extend({"filename":row[2],"result":row[3]} for row in chosen)
    counts["directRules"]=chosen[0][3].get("directRawRules",{})
    assert all(r[3].get("directRawRules",{})==counts["directRules"] for r in chosen)
    out[str(side)]=counts
totals={k:sum(r[k] for r in out.values()) for k in ["anchors","geometries","joined","availableMultisetPairs","allRawCoveredPairs","searchNodes","capped","witnesses"]}
payload={"scope":"All 30,610 original raw small-side anchors; all physical multisets in contact source positions 0–1549, and all previously realizable disjoint oblong leaves from 130,935 recipes. Additional direct rules, when used, are recorded per side.","results":out,"totals":totals,"source_rows":all_files}
args.output.write_bytes(gzip.compress((json.dumps(payload,separators=(",",":"))+"\n").encode(),compresslevel=8,mtime=0))
print(json.dumps(totals))
