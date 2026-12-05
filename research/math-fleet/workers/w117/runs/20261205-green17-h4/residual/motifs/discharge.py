"""Discharge every seed assumption and derive its negated clause in the unguarded CNF."""
import argparse
import gzip
import json
from pathlib import Path

from residual_rup import read_inputs, replay


def unit_chain(db, conclusion, hints, simplify):
    truth={-v for v in conclusion}
    if any(-v in truth for v in truth):
        raise ValueError("tautological conclusion")
    used=[]
    for h in hints:
        assert 1<=h<=len(db)
        clause=db[h-1]
        if any(l in truth for l in clause):
            if simplify:
                continue
            raise ValueError("satisfied hint in reduced proof")
        free=[l for l in clause if -l not in truth]
        assert len(free)<=1
        used.append(h)
        if not free:
            return used
        truth.add(free[0])
    raise ValueError("chain did not derive contradiction")


def derive(database, count, seed, original):
    geometry=database[:count]
    replay(geometry,seed,original)
    guard=[-s for s in seed]
    old_boundary=count+len(seed)
    newdb=list(database)
    renumber={}
    lifted=[]
    for j,(clause,hints) in enumerate(original,1):
        key=old_boundary+j
        joint=list(dict.fromkeys(guard+clause))
        if any(-v in joint for v in joint):
            renumber[key]=None
            continue
        ids=[]
        for h in hints:
            if h<=count:
                ids.append(h)
            elif h>old_boundary:
                previous=renumber[h]
                if previous is not None:
                    ids.append(previous)
        clean=unit_chain(newdb,joint,ids,True)
        lifted.append([joint,clean])
        newdb.append(joint)
        renumber[key]=len(newdb)
    assert lifted[-1][0]==guard
    check=list(database)
    for c,hs in lifted:
        assert unit_chain(check,c,hs,False)==hs
        check.append(c)
    return lifted


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path)
    p.add_argument("seeds",type=Path)
    p.add_argument("out",type=Path)
    a=p.parse_args()
    base,_,_=read_inputs(a.root/"inputs")
    a.out.mkdir(exist_ok=True,parents=True)
    for f in sorted(a.seeds.glob("seed-*.json.gz")):
        r=json.loads(gzip.decompress(f.read_bytes()))
        trace=derive(base,r["original_family_clause_count"],r["seed"],r["geometric_steps"])
        record={"from_seed":f.name,"number_of_original_clauses":len(base),
                "conclusion":trace[-1][0],"steps":trace}
        target=a.out/f.name
        target.write_bytes(gzip.compress((json.dumps(record,separators=(",",":"))+"\n").encode(),
                                        compresslevel=6,mtime=0))
        print(f.name,"genuine unguarded RUP",len(trace),"steps",flush=True)
