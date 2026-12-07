"""Resume only the certified 1173 hyperplane branch; save one file per proof prefix."""
import argparse
import hashlib
import json
import os
import subprocess
from collections import deque
from pathlib import Path

Here=Path(__file__).resolve().parent
Inputs=[Here.parents[2]/"restored-native-pilot/full-unpointed.txt",
        Here.parents[1]/"native-new-short/constraints.txt",
        Here.parents[1]/"native-new-short/signed-families.txt"]
def hash_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def split_paths(p):
    out=[]
    for line in p.read_text().splitlines():
        prefix,*items=line.split()
        if prefix!="O": raise RuntimeError("physical packing requires separate examination: "+line)
        out.append([int(x) for x in items])
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("mark",type=int,choices=[343,344,345,346,347,348,349,350,351,352,353,354,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,9197,9198,9199,9276,9277])
    ap.add_argument("--budget",type=int,default=50000)
    ap.add_argument("--new-nodes",type=int,default=4000000)
    ap.add_argument("--inputs", nargs=3, type=Path, metavar=("GEOMETRY","CONSTRAINTS","SIGNED"))
    a=ap.parse_args()
    inputs=a.inputs or Inputs
    seed=next(r for r in json.loads((Here/"original-41-roots.json").read_text()) if r["id"]==a.mark)
    dest=Here/str(a.mark);dest.mkdir(exist_ok=True)
    book=dest/"completed-packets.jsonl"
    papers=[json.loads(s) for s in book.read_text().splitlines()] if book.exists() else []
    roots=deque([([1572,a.mark],1000)])
    for row in papers:
        path,limit=roots.popleft()
        if path!=row["path"] or (limit and limit!=row["budget"]):raise ValueError("stale or overlapping journal")
        roots.extend((q,None) for q in row["open"])
    work=0
    solver=subprocess.Popen([Here/"bounded",*inputs,str(a.mark)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
    with book.open("a",buffering=1) as log:
        while roots and work<a.new_nodes:
            path,initial=roots.popleft()
            limit=initial or min(a.budget,a.new_nodes-work)
            tag=f"{len(papers):07d}"; stem=dest/tag
            solver.stdin.write(f"{limit} {stem} "+" ".join(map(str,path))+"\n");solver.stdin.flush()
            response=solver.stdout.readline().split()
            if len(response)!=2:raise RuntimeError(f"unfinished solver record {path}: {response}")
            nodes,leaves=map(int,response);raw=stem.with_suffix(".bin");op=stem.with_suffix(".open")
            rest=split_paths(op)
            if raw.stat().st_size!=nodes:raise RuntimeError("incomplete proof bytes")
            item={"n":len(papers),"path":path,"budget":limit,"nodes":nodes,"empty":leaves,"preorder":hash_file(raw),"open":rest}
            if initial and (item["preorder"]!=seed["preorder_prefix_sha256"] or rest!=seed["open_paths"] or leaves!=seed["closed_leaves"]):
                raise RuntimeError("prior public frontier disagrees")
            log.write(json.dumps(item,separators=(",",":"))+"\n");log.flush();os.fsync(log.fileno())
            roots.extend((q,None) for q in rest)
            papers.append(item);work+=nodes
    solver.stdin.close()
    if solver.wait()!=0:raise RuntimeError("worker did not exit cleanly")
    summary={"mark":a.mark,"verified_predecessor":"546777d264027fe2710cad1e75a6e7f7b42530dc","inputs":{k.name:hash_file(k) for k in inputs},
             "saved_packets":len(papers),"total_nodes":sum(r["nodes"] for r in papers),"empty_groups":sum(r["empty"] for r in papers),"original_1000_node_prefix":seed["preorder_prefix_sha256"],
             "remaining":[p for p,_ in roots],"complete":not roots}
    if not roots:
        lookup={tuple(r["path"]):r for r in papers};seen=set()
        with (dest/"full.bin").open("wb") as dst:
            def append(p):
                if tuple(p) in seen:raise RuntimeError("duplicate branch")
                seen.add(tuple(p));r=lookup[tuple(p)]
                f=dest/(f'{r["n"]:07d}.bin')
                if hash_file(f)!=r["preorder"]:raise RuntimeError("preorder damage")
                dst.write(f.read_bytes())
                for q in r["open"]:append(q)
            append([1572,a.mark])
        if len(seen)!=len(papers):raise RuntimeError("unreachable packets")
        summary["full_sha256"]=hash_file(dest/"full.bin")
    report=dest/("status-"+str(len(papers))+".json");report.write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps({k:(len(v) if k=="remaining" else v) for k,v in summary.items()}),flush=True)
if __name__=="__main__":main()

