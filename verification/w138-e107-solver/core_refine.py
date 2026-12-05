"""Generate smaller, fully lifted RUP refutations by restricting to prior full-geometry unsatisfiable cores."""
import argparse
import gzip
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
from solve import VARS, ROWS, OUT, sha, encode, dimacs, replay, TARGET

def entries(lines):
    for line in lines:
        words=line.split()
        if not words or words[0]=='c' or words[1]=='d':
            continue
        words=list(map(int,words));z=words.index(0,1)
        yield words[0],words[1:z],words[z+1:-1]

def used_original(source):
    return sorted({j for _,_,hs in entries(gzip.decompress(source.read_bytes()).decode().splitlines())
                   for j in hs if j<=len(ROWS)})

def refine(start, output, cadical, seed, command_options):
    active=used_original(start)
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        orig=tmp/"original";dimacs(orig,list(range(1,len(VARS)+1)))
        rng=random.Random(seed)
        perm=list(range(1,len(VARS)+1));rng.shuffle(perm)
        undo=[0]*len(VARS)
        for i,x in enumerate(perm,1):undo[x-1]=i
        rng.shuffle(active)
        cnf=tmp/"core.cnf";raw=tmp/"core.lrat";lift=tmp/"lift.lrat";check=tmp/"verified.lrat"
        with cnf.open("w") as f:
            print("p cnf",len(VARS),len(active),file=f)
            for i in active:print(*(encode(l,perm) for l in ROWS[i-1][1]),0,file=f)
        cmd=[cadical,*command_options,"--lrat","--no-binary",str(cnf),str(raw)]
        run=subprocess.run(cmd,stdout=subprocess.DEVNULL,timeout=120)
        if run.returncode!=20:raise RuntimeError(f"core solver exit {run.returncode}")
        def orig_id(j):
            return active[j-1] if j<=len(active) else j-len(active)+len(ROWS)
        with raw.open() as src, lift.open('w') as dst:
            for i,cl,hs in entries(src):
                if any(j<=0 for j in hs):raise RuntimeError("RAT trace outside RUP checker")
                print(orig_id(i),*(encode(l,undo) for l in cl),0,*(orig_id(j) for j in hs),0,file=dst)
        replay(orig,lift,check)
        raw=check.read_bytes()
        out=gzip.compress(raw,compresslevel=6,mtime=0)
        output.write_bytes(out)
        steps=list(entries(raw.decode().splitlines()))
        return {"input_certificate":sha(gzip.decompress(start.read_bytes())),"certificate":sha(raw),
                "proof_file":output.name,"seed":seed,"options":command_options,
                "initial_core":len(active),"final_core":len(used_original(output)),
                "steps":len(steps),"hints":sum(len(x[2]) for x in steps),"bytes_gz":len(out)}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("cadical");p.add_argument("start",type=Path);p.add_argument("out",type=Path)
    p.add_argument("--rounds",type=int,default=10);p.add_argument("--seed",type=int,default=731)
    p.add_argument("--flags", default="--plain --stabilizeonly --no-chrono")
    a=p.parse_args()
    a.out.mkdir(exist_ok=True,parents=True);current=a.start
    receipts=[]
    for j in range(a.rounds):
        output=a.out/f"c{j+1}.lrat.gz"
        record=refine(current,output,a.cadical,a.seed+j,a.flags.split())
        receipts.append(record);current=output
        (a.out/"CORE_RECEIPT.json").write_text(json.dumps({"target":TARGET,"rounds":receipts},indent=2)+"\n")
        print(json.dumps(record),flush=True)

if __name__=="__main__":main()
