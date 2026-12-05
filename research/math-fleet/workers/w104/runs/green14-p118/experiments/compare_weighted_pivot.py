"""Measure two pivot choices on the same exact historical board pins and deductions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, hashlib, json, os, subprocess, time

parser=argparse.ArgumentParser()
parser.add_argument("source",type=Path)
parser.add_argument("binary",type=Path)
parser.add_argument("states",type=Path)
parser.add_argument("previous",type=Path)
parser.add_argument("out",type=Path)
args=parser.parse_args()
sources=args.source.resolve()
baseline=json.loads(args.previous.read_bytes())
states={int(s.split()[0]):s for s in args.states.read_text().splitlines()}
plans={}
for f in (sources/"chunks").glob("plan-*.json"):
    d=json.loads(f.read_bytes());plans[d["leaf"]]=d["plan_by_split_index"]
for f in (sources.parent/"upstream").glob("state-*.json"):
    d=json.loads(f.read_bytes());plans.setdefault(int(f.stem.split("-")[-1]),d["planner"]["plan_by_split_index"])
results=[]
with TemporaryDirectory() as tmp:
    schedules=Path(tmp)/"plans"
    schedules.write_text("".join(f"{i} {len(p)} "+" ".join(map(str,p))+"\n" for i,p in plans.items()))
    for entry in baseline["rows"]:
        case=entry["id"]
        row={"id":case,"baseline":entry["pair"]}
        for setting in ["all","near"]:
            env={**os.environ}
            env.pop("THREE_PIVOT_NEAR",None)
            if setting=="near":env["THREE_PIVOT_NEAR"]="1"
            begin=time.monotonic()
            answer=subprocess.check_output([str(args.binary.resolve()),"5","24",str(schedules),"2"],
                                            input=states[case]+"\n",text=True,env=env)
            record=list(map(int,answer.split()))
            assert record[0]==case and len(record)==6 and record[1]+1==record[2]
            row[setting]=record;row[setting+"_seconds"]=round(time.monotonic()-begin,3)
        results.append(row)
        receipt={"native_only":True,"same_exact_inputs":hashlib.sha256(args.states.read_bytes()).hexdigest(),
                 "selected":baseline["selected"],"columns":baseline["pair_columns"],"rows":results}
        args.out.write_text(json.dumps(receipt,indent=2)+"\n")
        print(case,*(row[k][2] for k in ("baseline","all","near")),flush=True)
