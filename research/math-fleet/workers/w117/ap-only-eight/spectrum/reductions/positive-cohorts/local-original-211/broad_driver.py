import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from verify_ordinal import source_verifier

BASE = Path(__file__).resolve().parent
SOURCE = BASE / "original.cnf"
SHA = "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
if hashlib.sha256(SOURCE.read_bytes()).hexdigest()!=SHA:
    raise ValueError("unexpected original source bytes")
def verify(data,guard):
    if not (BASE/"verify-source").exists():
        return source_verifier(SOURCE)(data,guard)
    command=[BASE/"verify-source", SOURCE, "/dev/stdin", *map(str,guard)]
    return json.loads(subprocess.run(command,input=data,capture_output=True,check=True).stdout)
rows = [list(map(int,line.split()[:-1])) for line in SOURCE.read_text().splitlines()[1:]]
def sha(data):
    return hashlib.sha256(data).hexdigest()
def write(path,data):
    temp=path.with_suffix(path.suffix+".tmp")
    temp.write_text(json.dumps(data,separators=(",",":")))
    temp.replace(path)
def positive(db,guard,hints):
    state=set(guard)
    for i,h in enumerate(hints):
        c=db[h-1]
        assert not any(v in state for v in c)
        remaining=[v for v in c if -v not in state]
        if not remaining:
            assert i+1==len(hints)
            return
        assert len(remaining)==1
        state.add(remaining[0])
    raise AssertionError("no terminal conflict")
def solve(case, seed, directory, cap):
    directory.mkdir(parents=True,exist_ok=True)
    record=directory/"result.json"
    prior=None
    if record.is_file():
        prior=json.loads(record.read_text())
        assert seed==prior["seed"]
        if prior["status"]=="source_replayed" or prior["cap"]>=cap:
            return prior
    order=directory/"order.u16"
    if not order.is_file():
        subprocess.run(["node",BASE/"edge_order.cjs",json.dumps(seed),order],check=True)
    raw=directory/"current.u16"
    recovered=None
    if raw.exists():
        try:
            recovered=verify(raw.read_bytes(),seed)
        except (subprocess.CalledProcessError,ValueError):
            pass
    continuation=None
    retained=directory/"bounded-prefix.u16.gz"
    if recovered is None and prior and prior.get("prefix_sha256") and retained.exists():
        try:
            from resume_partial import resume
        except ModuleNotFoundError:
            sys.path.insert(0,str(BASE/"retained-original"))
            from resume_partial import resume
        data=gzip.decompress(retained.read_bytes())
        assert sha(data)==prior["prefix_sha256"] and sha(order.read_bytes())==prior["ordering_sha256"]
        old=directory/"retained.u16"
        old.write_bytes(data)
        continuation=resume(BASE,SOURCE,seed,order,old,raw,cap)
        old.unlink()
        if continuation["complete"]:
            recovered=continuation["independent_full_original_replay"]
        r=subprocess.CompletedProcess([],20 if continuation["complete"] else 0,
            "Continued verified prefix from "+str(continuation["retained_words"])+" words", "")
    elif recovered is None:
        r=subprocess.run([BASE/"ranked-c",SOURCE,raw,str(cap),*map(str,seed)],env={**os.environ,"W117_EDGE_ORDER":str(order)},capture_output=True,text=True)
    else:
        r=subprocess.CompletedProcess([],20,"Recovered an independently verified complete raw preorder", "")
    if r.returncode not in [0,20]:
        raise RuntimeError(r.stderr+r.stdout)
    item={"seed":seed,"cap":cap,"search":r.stdout.strip(),"ordering_sha256":sha(order.read_bytes()),"status":"bounded"}
    if r.returncode==20:
        data=raw.read_bytes()
        item["replay"]=recovered or verify(data,seed)
        assert item["replay"]["nodes"]*2==len(data)
        packed=gzip.compress(data,compresslevel=2,mtime=0)
        dest=directory/"original.u16.gz"
        dest.write_bytes(packed)
        assert sha(gzip.decompress(dest.read_bytes()))==sha(data)
        item.update(status="source_replayed",raw_sha256=sha(data),gzip_sha256=sha(packed),bytes=len(data),gzip_bytes=len(packed))
    else:
        data=raw.read_bytes()
        assert len(data)>0 and len(data)%2==0
        saved=gzip.compress(data,compresslevel=2,mtime=0)
        staged=directory/"bounded-prefix.tmp"
        staged.write_bytes(saved)
        assert sha(gzip.decompress(staged.read_bytes()))==sha(data)
        staged.replace(retained)
        item.update(prefix_sha256=sha(data),prefix_words=len(data)//2,prefix_gzip_sha256=sha(saved))
    if continuation is not None:
        write(directory/"continuation.json",continuation)
    write(record,item)
    raw.unlink()
    return item
def main():
    a=argparse.ArgumentParser()
    a.add_argument("--lane",type=int,required=True);a.add_argument("--lanes",type=int,required=True)
    a.add_argument("--ids",type=Path,default=BASE/"assigned.json");a.add_argument("--cap",type=int,default=2800000);a.add_argument("--out",type=Path,required=True)
    a.add_argument("--extend-single",type=int,default=0)
    args=a.parse_args()
    ids=json.loads(args.ids.read_text())
    for cid in ids[args.lane::args.lanes]:
        ppath=BASE/"plans"/(str(cid)+".json")
        while not ppath.is_file(): time.sleep(1)
        p=json.loads(ppath.read_text())
        assert p["id"]==cid
        children=p["children"]
        positive(rows+[[-v for v in g] for g in children],p["seed"],p["join"]["hints"])
        casepath=args.out/str(cid)
        results=[]
        for pick,seed in zip(p["order"],children):
            out=solve(cid,seed,casepath/str(pick),args.cap)
            results.append(out)
        unfinished=[j for j,r in enumerate(results) if r["status"]!="source_replayed"]
        if len(unfinished)==1 and args.extend_single>args.cap:
            j=unfinished[0];results[j]=solve(cid,children[j],casepath/str(p["order"][j]),args.extend_single)
        complete=all(r["status"]=="source_replayed" for r in results)
        info={"id":cid,"guard":p["seed"],"source_sha256":SHA,"source_row":p["source_row"],"order":p["order"],"join":p["join"]["hints"],"complete":complete,"children":[{"pick":k,**r} for k,r in zip(p["order"],results)]}
        write(casepath/"summary.json",info)
        print(cid,complete,sum(r["status"]=="source_replayed" for r in results),len(results),sum(r.get("replay",{}).get("nodes",0) for r in results),flush=True)
if __name__=="__main__":
    main()
