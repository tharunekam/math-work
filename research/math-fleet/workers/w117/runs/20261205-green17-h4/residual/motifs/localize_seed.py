"""Localize red-only certificates to intervals, then check their lift to the full board."""
import argparse
import gzip
import json
from pathlib import Path
import tempfile

from red_only import probe
from residual_rup import read_inputs,replay


def solve(root,seedpath,out,solver,budget):
    db,_,_=read_inputs(root/"inputs")
    num=len(db)-142
    record=json.loads(gzip.decompress(seedpath.read_bytes()))
    seed=record["seed"]
    padvalues=[0,8,16,24,32,48,64,80,96,128]
    seen=set()
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        cnf,pr=Path(tmp)/"w.cnf",Path(tmp)/"w.lrat"
        for pad in padvalues:
            lo,hi=max(1,min(seed)-pad),min(278,max(seed)+pad)
            if (lo,hi) in seen or (lo==1 and hi==278):
                continue
            seen.add((lo,hi))
            refs=[i for i,c in enumerate(db[:num],1) if all(lo<=abs(v)<=hi for v in c)]
            local=[db[i-1] for i in refs]
            body="".join(" ".join(map(str,c))+" 0\n" for c in local).encode()
            proof=probe(local,body,seed,budget,solver,cnf,pr)
            if proof is None:
                continue
            size=len(local)
            mapped=[[c,[refs[h-1] if h<=size else h-size+num for h in hs]] for c,hs in proof]
            replay(db[:num],seed,mapped)
            data={"seed":seed,"from_ledger_index":record["from_ledger_index"],
                  "geometric_steps":mapped,"original_family_clause_count":num,
                  "verified_window":[lo,hi],"full_formula_clauses":len(db)}
            path=out/seedpath.name
            path.write_bytes(gzip.compress((json.dumps(data,separators=(",",":"))+"\n").encode(),
                                         compresslevel=6,mtime=0))
            print(seedpath.name,lo,hi,"steps",len(proof),"isometric placements",2*(279-(hi-lo+1)),flush=True)
            return
    print(seedpath.name,"no smaller window at budget",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("seeds",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("solver")
    p.add_argument("--conflicts",type=int,default=1800)
    a=p.parse_args()
    for f in sorted(a.seeds.glob("seed-*.json.gz")):
        solve(a.root,f,a.out,a.solver,a.conflicts)
