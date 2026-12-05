"""Recheck all still-open sectors at the latest two certified sample sizes."""
import argparse
import importlib.util
import json
from pathlib import Path
import sys

def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

here=Path(__file__).resolve().parent
check=load_module("rank9_wildcard_search",here/"check-wildcards.py")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("directory",type=Path)
parser.add_argument("--max-quota-fraction",type=float,default=1)
args=parser.parse_args()
cases=json.loads((args.directory/"cases.json").read_text())
out=args.directory/"sector-results.json"
rows=json.loads(out.read_text()) if out.exists() else {}
for parity in (0,1):
    sample=json.loads((args.directory/f"points-{parity}.json").read_text())
    points=sample["points"]
    values=[check.fibonacci(s)+check.fibonacci(t)**2 for s,t in points]
    assert len(points)==len(set(values))==sample["N"]
    columns={}
    for m,c in sorted(cases.items(),key=lambda item:int(item[0])):
        tag=f"{parity}/{m}"
        old=rows.get(tag)
        if old and (old["feasible"] is False or old["samples"]>=len(points)):continue
        if c["quota"]>args.max_quota_fraction*len(points):continue
        for p in c["ps"]:
            if p not in columns:columns[p]=check.compressed_column(values,p)
        feasible,cnt=check.exclude([columns[p] for p in c["ps"]],len(points),c["quota"])
        rows[tag]=dict(parity=parity,M=int(m),samples=len(points),wildcards=c["quota"],
                       primes=len(c["ps"]),feasible=feasible,**cnt)
        pending=out.with_suffix('.part')
        pending.write_text(json.dumps(rows,sort_keys=True,indent=2)+'\n')
        pending.replace(out)
        print(json.dumps(rows[tag]),flush=True)
print("excluded",sum(row["feasible"] is False for row in rows.values()),"of",2*len(cases))
