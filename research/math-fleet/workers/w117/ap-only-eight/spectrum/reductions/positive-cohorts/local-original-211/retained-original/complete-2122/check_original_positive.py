"""Verify every original-only LRAT hint without retaining the derivation graph."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from independent_lift import bits, strict

def sha(p):
    h=hashlib.sha256()
    with p.open("rb") as src:
        for part in iter(lambda:src.read(1024*1024),b""):h.update(part)
    return h.hexdigest()
def check(source,proof,out):
    if sha(source)!="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729":
        raise ValueError("incorrect source CNF")
    with source.open() as f:
        header=f.readline();db=[(0,0)]+[bits(list(map(int,s.split()[:-1]))) for s in f]
    if len(db)!=21603:raise ValueError("incomplete source")
    count=hints=0;final=None
    with proof.open() as tape:
        for line in tape:
            w=list(map(int,line.split()));z=w.index(0);clause=w[1:z];prior=w[z+1:-1]
            if w[0]!=len(db) or w[-1] or not prior or any(h<=0 or h>=len(db) for h in prior):
                raise ValueError("invalid original proof ID")
            strict(db,clause,prior)
            db.append(bits(clause));count+=1;hints+=len(prior);final=clause
    result=dict(original_sha256=sha(source),proof_sha256=sha(proof),positive_additions=count,
                strictly_checked_positive_hints=hints,final_derived_clause=final,final_id=len(db)-1,
                proof_bytes=proof.stat().st_size)
    out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)
if __name__=="__main__":
    a=argparse.ArgumentParser()
    for k in ("source","proof","out"):a.add_argument(k,type=Path)
    args=a.parse_args();check(args.source,args.proof,args.out)
