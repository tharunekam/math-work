"""Resume a conditional CaDiCaL proof with recent verified, short learned clauses."""
import argparse
import hashlib
import json
from pathlib import Path


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def checkpoint(formula, partial, target, meta, limit):
    lines = formula.read_bytes().splitlines(keepends=True)
    n = int(lines[0].split()[3])
    source = [tuple(map(int,row.split()[:-1])) for row in lines[1:]]
    assigned = {c[0] for c in source if len(c)==1}
    while True:
        prior=len(assigned)
        for c in source:
            if not any(x in assigned for x in c):
                alive=[x for x in c if -x not in assigned]
                if not alive: raise ValueError("input unexpectedly unit-refuted")
                if len(alive)==1:assigned.add(alive[0])
        if prior==len(assigned):break
    chosen = {}
    with partial.open() as data:
        for line in data:
            w=line.split()
            if w[1]=="d":
                for h in w[2:-1]:chosen.pop(int(h),None)
                continue
            z=w.index("0")
            if z>23:continue
            clause=tuple(map(int,w[1:z]))
            if any(x in assigned for x in clause):continue
            width=sum(-x not in assigned for x in clause)
            if 0<width<=12:chosen[int(w[0])]=(width,clause)
    seen=set()
    picks=[]
    for k,(width,c) in sorted(chosen.items(), key=lambda t:(t[1][0],-t[0])):
        key=frozenset(c)
        if key not in seen:
            picks.append((k,c))
            seen.add(key)
            if len(picks)==limit:break
    with target.open("wb") as f:
        f.write(f"p cnf 278 {n+len(picks)}\n".encode())
        for line in lines[1:]:f.write(line)
        for _,c in picks:f.write((" ".join(map(str,c))+" 0\n").encode())
    record=dict(input_sha256=sha(formula), earlier_lrat_sha256=sha(partial), input_rows=n,
                assigned_source_bcp=sorted(assigned,key=abs), selected_prior_lrat_ids=[h for h,_ in picks],
                selected_count=len(picks), resumed_input_sha256=sha(target))
    meta.write_text(json.dumps(record,indent=2)+"\n")
    print(n,len(picks),record["resumed_input_sha256"],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    for name in ("formula","prior","out","metadata"):p.add_argument(name,type=Path)
    p.add_argument("--limit",type=int,default=5500)
    args=p.parse_args()
    checkpoint(args.formula,args.prior,args.out,args.metadata,args.limit)
