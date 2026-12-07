"""Add independently certified native-choice clauses and direct two-mark conflicts."""
import argparse
import csv
import functools
import importlib.util
import itertools
import json
import shutil
from pathlib import Path

def imported(name,file):
    spec=importlib.util.spec_from_file_location(name,file)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod

def main():
    p=argparse.ArgumentParser()
    for name in ["domain","signed","forced","marks","cnf","guards"]:p.add_argument("--"+name,required=True)
    p.add_argument("--pivot",type=int,required=True);p.add_argument("--cover",type=int,choices=range(1,38),default=37)
    args=p.parse_args();mod=imported("native","solve-native-selected.py")
    geoms,groups,anchors,mvar=mod.encode(args)
    additional=Path(args.cnf+".extra")
    blocked=json.load(open(args.guards))["clauses"]
    clauses={tuple(sorted(-mvar[tuple(v)] for v in c["guard_marks"])) for c in blocked
             if all(tuple(v) in mvar for v in c["guard_marks"])}
    def bits(s):return sum(1<<i for i in set(s))
    @functools.lru_cache(maxsize=100000)
    def secant(a,b):return bits(mod.other_points(a,b))
    alternatives=[]
    for (h,q),lit in sorted(mvar.items()):
        pos={a for k,a in enumerate(geoms[h]) if q>>k&1}
        neg=set(geoms[h])-pos
        all_short=pos|anchors
        forbid=0
        for a,b in itertools.combinations(sorted(all_short),2):forbid|=secant(a,b)
        assert not forbid&bits(all_short) and not neg&anchors
        alternatives.append((lit,h,bits(pos),bits(neg),forbid))
    n_binary=0
    with additional.open("w") as f:
        for c in sorted(clauses):f.write(" ".join(map(str,c))+" 0\n")
        for i,(x,h,a,b,c) in enumerate(alternatives):
            for y,k,d,e,z in itertools.islice(alternatives,i):
                if h==k or b&(d|e) or a&e or c&d or z&a:
                    f.write(f"-{x} -{y} 0\n");n_binary+=1
    source=Path(args.cnf);tmp=Path(args.cnf+".merged")
    with source.open("rb") as f,tmp.open("wb") as out,additional.open("rb") as extra:
        header=f.readline().split();variables=int(header[2]);prior=int(header[3])
        out.write(f"p cnf {variables} {prior+len(clauses)+n_binary}\n".encode())
        shutil.copyfileobj(f,out);shutil.copyfileobj(extra,out)
    tmp.replace(source);additional.unlink()
    print(json.dumps({"requested":args.cover,"native_marks":len(mvar),"variables":variables,
                      "prior_clauses":prior,"guarded_clauses":len(clauses),"direct_binary":n_binary}))
if __name__=="__main__":main()
