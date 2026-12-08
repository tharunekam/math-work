"""Join exact parity counts, source pins and independently refactored extremal witnesses."""
import json
import os
from pathlib import Path
import sys
from importlib.util import spec_from_file_location, module_from_spec

root=Path(sys.argv[1])
proof=Path(sys.argv[2])
out=Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
base=proof/"research/math-fleet/workers/w47/runs/a154258/interval/hosted-4t/"
spec=spec_from_file_location("fourth_trillion_check",base/"check.py")
checker=module_from_spec(spec)
spec.loader.exec_module(checker)
oracle=checker.Oracle(checker.TOP)
source=os.environ["SOURCE_PIN"]
summary={"status":"complete numerical segmented sieve","uncovered":0,
         "range":[3000000000001,4000000000000],"consecutive_prefix":[5,4000000000000],
         "previous_prefix_commit":"32fb1fc89d1f61142f66017be9b48f7eb5bbc69a",
         "source":source,"workflow":os.environ["GITHUB_RUN_ID"],"shards":[]}
next_input=3000000000001
total=[0,0]
rowcount=0
witnesses=0
factors=0
for shard in range(1,11):
    directory=root/("fourth-trillion-shard-"+str(shard))
    assert (directory/"source-commit").read_text().strip()==source
    data=json.loads((directory/"rows.json").read_text())
    assert data["low"]==next_input and data["high"]==next_input+100000000000-1
    assert len(data["rows"])==40 and data["shard"]==shard
    for k in range(0,40,2):
        lo=next_input
        hi=lo+5000000000-1
        for parity,record in enumerate(data["rows"][k:k+2]):
            assert record["parity"]==["even","odd"][parity]
            assert (record["low"],record["high"],record["count"])==(lo,hi,2500000000)
            assert record["uncovered"]==0 and record["small_hits"]+record["large_hits"]==record["count"]
            if record["large_hits"]:
                cert=oracle.first(record["first_maximizer"])
                assert cert==record["independent_extremum"]
                assert cert["shift"]==record["largest_large_minimum_shift"] and cert["n"]%2==parity
                assert (cert["shift"]+(parity==0))//2>checker.CAP
                witnesses+=1
                factors+=len(cert["lower_shift_factors"])
            else:
                assert record["first_maximizer"]==record["largest_large_minimum_shift"]==0
            total[parity]+=record["count"]
            rowcount+=1
        next_input=hi+1
    dest=out/("shard-"+str(shard).zfill(2)+".json")
    dest.write_text(json.dumps(data,separators=(",",":"))+"\n")
    summary["shards"].append({"shard":shard,"low":data["low"],"high":data["high"],"receipt":dest.name})
assert next_input==4000000000001 and total==[500000000000,500000000000] and rowcount==400
summary.update(parity_counts=total,rows=rowcount,independently_reconstructed_extrema=witnesses,
               verified_smaller_displacement_factors=factors)
(out/"complete-four-trillion.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary),flush=True)
