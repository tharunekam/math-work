"""Verify complete coverage of a deterministic right-anchor partition at every length."""
import argparse, csv, json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("targets",type=Path)
p.add_argument("directory",type=Path)
p.add_argument("shards",type=int)
p.add_argument("limit",type=int)
args=p.parse_args()
if args.shards<=0 or not 1<=args.limit<=90:raise SystemExit("invalid universe")
targets=dict(tuple(map(int,row.split())) for row in args.targets.read_text().splitlines())
tables={}
for index in range(args.shards):
    matches=list(args.directory.rglob(f"shard-{index}.tsv"))
    if len(matches)!=1:raise ValueError(f"expected one receipt for shard {index}")
    with matches[0].open() as f:
        rows=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f,delimiter="\t")]
    if [r["n"] for r in rows]!=list(range(1,args.limit+1)):raise ValueError("incomplete shard")
    tables[index]=rows
certified={}
for n in range(1,args.limit+1):
    rows=[tables[pos][n-1] for pos in range(args.shards)]
    total=rows[0]["total"]
    for i,r in enumerate(rows):
        if (r["n"],r["bound"],r["shard"],r["shards"],r["total"],r["counterexamples"]) != (n,targets[n],i,args.shards,total,0):
            raise ValueError(f"inconsistent row at n={n} shard {i}")
        if r["checked"] != len(range(i,total,args.shards)):raise ValueError("partition coverage mismatch")
    if sum(r["checked"] for r in rows)!=total:raise ValueError("missing right anchors")
    certified[n]={"upper":targets[n],"anchor_cases":total,"search_nodes":sum(r["nodes"] for r in rows)}
print(json.dumps({"scope":"C++ exhaustive verification conditional on correctness of the search implementation. No Lean verdict.","rows":certified},indent=2))
