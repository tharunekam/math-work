"""Compare equivalent prefix-chain encodings on the unpartitioned H2 instance."""
from itertools import combinations
from pathlib import Path
import argparse
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"cert"))
from geometric_cnf import instance


def extended(variant):
    vs, original = instance()
    vs = vs + [("auxiliary",tag,a,b) for tag in [6,7,8,9,10] for a,b in combinations(range(16),2)]
    idx = {k:i for i,k in enumerate(vs,1)}
    aux = lambda k,a,b:idx["auxiliary",k,a,b]
    col = lambda a,b,c:idx["color",a,b,c]
    extra = []
    for a,b,c in combinations(range(16),3):
        g = col(a,b,c)
        def add(name,*l):extra.append(((name,a,b,c),tuple(l)))
        add("prefix3True",-g,aux(7,b,c))
        add("prefix3False",g,aux(6,b,c))
        add("prefix4True",-aux(7,a,b),-g,aux(9,b,c))
        add("prefix4False",-aux(6,a,b),g,aux(8,b,c))
        add("prefix5False",-aux(8,a,b),g,aux(10,b,c))
        add("true5PrefixForbidden",-aux(9,a,b),-g)
        add("false6PrefixForbidden",-aux(10,a,b),g)
    if variant=="prefix-only":
        original=[r for r in original if r[0][0] not in ("noTrue5","noFalse6")]
    if variant=="early":
        return vs,extra+original
    if variant=="old":
        return vs[:1040],original
    return vs,original+extra


def formula(vs,rows):
    return (f"p cnf {len(vs)} {len(rows)}\n" + "".join(" ".join(map(str,c))+" 0\n" for _,c in rows)).encode()


def run(solver,variant):
    vs,rows=extended(variant);data=formula(vs,rows)
    r=subprocess.run([solver,"--plain","--stabilizeonly","--no-chrono"],input=data,capture_output=True,timeout=150)
    if r.returncode != 20:raise ValueError((variant,r.returncode))
    c=int(re.search(rb"^c conflicts:\s+(\d+)",r.stdout,re.M)[1])
    return {"variant":variant,"variables":len(vs),"clauses":len(rows),"conflicts":c,"solver_exit":r.returncode}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument("solver");parser.add_argument("output",type=Path)
    args=parser.parse_args()
    records=[]
    for variant in ["old","prefix-only","late","early"]:
        result=run(args.solver,variant);records.append(result);print(result,flush=True)
        args.output.write_text(json.dumps(records,indent=2)+"\n")
