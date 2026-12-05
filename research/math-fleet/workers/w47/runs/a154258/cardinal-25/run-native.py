"""Run disjoint native cover partitions and persist each complete response."""
from pathlib import Path
import json
import subprocess
import sys

binary,matrix,parity,budget,destination=sys.argv[1:]
target=Path(destination)
target.mkdir(parents=True,exist_ok=True)
for three in [0,1,2,-1]:
    for five in [0,1,2,3,4,-1]:
        file=target/f"{parity}_{three}_{five}.json"
        if file.exists():continue
        with open(matrix) as source:
            result=subprocess.check_output([binary,budget,str(three),str(five)],stdin=source,text=True)
        k,a,b,ok,nodes,cuts=map(int,result.split())
        assert (k,a,b)==(int(budget),three,five)
        record=dict(parity=int(parity),budget=k,three=a,five=b,feasible=bool(ok),nodes=nodes,cuts=cuts)
        temp=file.with_suffix(".tmp")
        temp.write_text(json.dumps(record)+"\n")
        temp.replace(file)
        print(three,five,ok,nodes,flush=True)
