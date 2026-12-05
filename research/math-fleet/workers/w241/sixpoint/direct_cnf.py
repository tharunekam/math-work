"""Compare explicit forbidden joined chains, with their six ordered vertices, against endpoint auxiliary variables."""
from itertools import combinations
from pathlib import Path
import json
import re
import subprocess
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"cert"))
from geometric_cnf import instance


def rules(vs):
    ids = {q[1:]: i for i,q in enumerate(vs,1) if q[0]=="color"}
    for points in combinations(range(16),6):
        a,*inside,b=points
        for size in [2,3]:
            for false_inside in combinations(inside,size):
                true_inside=tuple(x for x in inside if x not in false_inside)
                false=(a,*false_inside,b);true=(a,*true_inside,b)
                clause=tuple(ids[false[i:i+3]] for i in range(len(false)-2))+tuple(-ids[true[i:i+3]] for i in range(len(true)-2))
                yield (("noJoined",*points,tuple(false_inside)),clause)


def run(solver,mode):
    vs,orig=instance();direct=list(rules(vs));nvars=len(vs)
    if mode=="direct":
        orig=[r for r in orig if r[0][0] in {"packet","noTrue5","noFalse6","unit"}]
        nvars=560
    src=orig+direct if mode!="direct-first" else direct+orig
    data=(f"p cnf {nvars} {len(src)}\n"+"".join(" ".join(map(str,c))+" 0\n" for _,c in src)).encode()
    p=subprocess.run([solver,"--plain","--stabilizeonly","--no-chrono"],input=data,capture_output=True,timeout=200)
    if p.returncode!=20:raise ValueError((mode,p.returncode))
    c=int(re.search(rb"^c conflicts:\s+(\d+)",p.stdout,re.M)[1])
    return {"name":mode,"variables":nvars,"clauses":len(src),"new_direct_clauses":len(direct),"conflicts":c,"exit":p.returncode}


if __name__=="__main__":
    records=[]
    for v in ["direct","hybrid","direct-first"]:
        r=run(sys.argv[1],v);records.append(r);print(r,flush=True)
        Path(sys.argv[2]).write_text(json.dumps(records,indent=2)+"\n")
