"""Generate and separately replay an energy certificate for a first-distance sector."""
import argparse
import json
import subprocess
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
CLI=HERE/"hybrid-shard.js"

def solve(order,first,folder):
    folder.mkdir(parents=True,exist_ok=True)
    all_rows=[]
    def visit(prefix):
        name="prefix-"+"-".join(map(str,prefix))
        packet=folder/(name+".json.gz")
        receipt=folder/(name+".receipt.json")
        if not receipt.exists():
            child=subprocess.run(["node","--max-old-space-size=96",str(CLI),"generate",str(packet),str(order),*map(str,prefix)],capture_output=True,text=True)
            if child.returncode:
                recover=child.returncode in (-9,137) or "search budget left a prefix of depth" in child.stderr or "heap out of memory" in child.stderr.lower()
                if not recover or len(prefix)>=order-3:
                    raise RuntimeError(f"{prefix}: {child.returncode} "+child.stderr[-600:])
                for d in range(order-1,0,-1):
                    if d not in prefix:visit((*prefix,d))
                return
            result=subprocess.run(["node","--max-old-space-size=96",str(CLI),"replay",str(packet)],capture_output=True,text=True,check=True)
            row=json.loads(result.stdout)
            assert row["prefix"]==list(prefix) and row["receipt"]["open"]=="0"
            receipt.write_text(json.dumps(row,indent=2)+"\n")
            print("verified",order,prefix,row["receipt"]["strict"],flush=True)
        row=json.loads(receipt.read_text())
        assert row["prefix"]==list(prefix)
        all_rows.append(row)
    if first<=3:
        for d in range(order-1,0,-1):
            if d!=first:visit((first,d))
    else:visit((first,))
    from math import factorial
    total=sum(int(r["receipt"]["strict"])+int(r["receipt"]["identity"]) for r in all_rows)
    identity=sum(int(r["receipt"]["identity"]) for r in all_rows)
    assert total==factorial(order-2) and identity==int(first==1)
    (folder/f"first-{first}-index.json").write_text(json.dumps({"n":order,"first":first,"covered":str(total),"identity":str(identity),"strict":str(total-identity),"prefixes":[r["prefix"] for r in all_rows],"originalRootVerdict":None},indent=2)+"\n")

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("order",type=int)
    parser.add_argument("folder",type=Path)
    parser.add_argument("first",type=int,nargs="+")
    args=parser.parse_args()
    for d in args.first:solve(args.order,d,args.folder)
