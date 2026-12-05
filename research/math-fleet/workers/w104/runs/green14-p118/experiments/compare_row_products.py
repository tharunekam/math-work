"""Compare the audited pair rule and three-row rule on identical immutable input states."""
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import subprocess
import time

parser=argparse.ArgumentParser()
parser.add_argument("pair",type=Path)
parser.add_argument("three",type=Path)
parser.add_argument("states",type=Path)
parser.add_argument("output",type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
baseline=json.loads((here/"pair-neighborhood-repeat.json").read_bytes())
ids=[v[0] for v in baseline["rows"]]
plans={}
for file in (here/"chunks").glob("plan-*.json"):
    obj=json.loads(file.read_bytes())
    plans[obj["leaf"]]=obj["plan_by_split_index"]
for file in (here.parent/"upstream").glob("state-*.json"):
    obj=json.loads(file.read_bytes())
    plans.setdefault(int(file.stem.split("-")[-1]),obj["planner"]["plan_by_split_index"])
states={int(s.split()[0]):s for s in args.states.read_text().splitlines()}
results=[]
with TemporaryDirectory() as folder:
    planfile=Path(folder)/"plans"
    planfile.write_text("".join(f"{i} {len(p)} "+" ".join(map(str,p))+"\n" for i,p in plans.items()))
    for case in ids:
        row={"id":case}
        for label,exe in [("pair",args.pair),("three",args.three)]:
            start=time.monotonic()
            res=subprocess.check_output([str(exe.resolve()),"5","24",str(planfile),"2"],
                      input=states[case]+"\n",text=True).strip()
            vals=list(map(int,res.split()))
            assert vals[0]==case and vals[1]+1==vals[2] and len(vals) in (6,9)
            row[label]=vals
            row[label+"_elapsed"]=round(time.monotonic()-start,3)
        results.append(row)
        output={"at":datetime.now(timezone.utc).isoformat(),"native_only":True,
                "input_sha256":hashlib.sha256(args.states.read_bytes()).hexdigest(),
                "pair_columns":baseline["columns"],"three_extra":["product_forces","product_conflicts","compatible_witness_triples_tested"],
                "selected":ids,"rows":results}
        args.output.write_text(json.dumps(output,indent=2)+"\n")
        print(case,row["pair"][2],row["three"][2],row["three"][-3:],flush=True)
