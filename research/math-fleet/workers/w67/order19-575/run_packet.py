"""Bounded worker for exact two-link LP exclusions of 575 edges on 19 vertices.

A finite row is completed only after the independent integer replay succeeds.
Every attempt has an exit record and distinct witness file. A retry resumes
already verified rows and can increase budgets for unresolved rows.
"""
import argparse, gzip, hashlib, json, os, subprocess, sys, time
from pathlib import Path
from tempfile import TemporaryDirectory

MODES=("cardinality","local","published-shapes")
p=argparse.ArgumentParser()
p.add_argument("--shard",type=int,default=0)
p.add_argument("--shards",type=int,default=1)
p.add_argument("--first",type=int,default=0)
p.add_argument("--past-last",type=int,default=2028)
p.add_argument("--exclude",nargs="*",type=int,default=[])
p.add_argument("--modes",nargs="+",choices=MODES,default=["local","published-shapes"])
p.add_argument("--nodes",type=int,default=1200)
p.add_argument("--seconds-per-mode",type=int,default=300)
p.add_argument("--out",type=Path,required=True)
p.add_argument("--sources",type=Path,default=Path(__file__).resolve().parent)
opt=p.parse_args()
if not __debug__:raise ValueError("ordinary Python mode required")
assert 0<=opt.shard<opt.shards and 0<=opt.first<=opt.past_last<=2028
assert opt.nodes>0 and opt.seconds_per_mode>0
out=opt.out.resolve();out.mkdir(parents=True,exist_ok=True)
sources=opt.sources.resolve()
env=dict(os.environ);env.update(OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
def digest(b):return hashlib.sha256(b).hexdigest()
def atomic(path,raw):
    tmp=path.with_suffix(path.suffix+".tmp")
    tmp.write_bytes(raw)
    os.replace(tmp,path)
def write_json(path,value):
    atomic(path,(json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode())
def call(command,timeout):
    try:
        q=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout,check=False)
        return q.returncode,q.stdout.decode(errors="replace")
    except subprocess.TimeoutExpired as e:
        return 124,(e.output or b"").decode(errors="replace")
ids=[i for i in range(opt.first,opt.past_last) if i%opt.shards==opt.shard and i not in set(opt.exclude)]
seen=[]
for i in ids:
    recordfile=out/f"row{i:04d}.record.json"
    old=json.loads(recordfile.read_bytes()) if recordfile.exists() else {}
    if old.get("state")=="verified":
        wb=(out/old["witness"]).read_bytes()
        if digest(wb)!=old["witness_gzip_sha256"] or old["row"]!=i:
            raise ValueError(f"bad earlier witness, row {i}")
        seen.append(old)
        continue
    row={"row":i,"state":"unresolved","attempts":old.get("attempts",[])}
    for mode in opt.modes:
        idx=len(row["attempts"])
        begin=time.monotonic()
        with TemporaryDirectory(prefix="ordering19-") as scratch:
            d=Path(scratch)
            code,log=call([sys.executable,str(sources/"n19_batch.py"),"--out",str(d),"--mode",mode,
                           "--nodes",str(opt.nodes),"--rows",str(i)],opt.seconds_per_mode)
            a={"mode":mode,"limit_nodes":opt.nodes,"limit_seconds":opt.seconds_per_mode,"exit":code,
               "elapsed_seconds":round(time.monotonic()-begin,3),"solver_log":log[-5000:]}
            row["attempts"].append(a)
            f=d/f"row{i:04d}.json"
            if code==0 and f.exists():
                raw=f.read_bytes()
                doc=json.loads(raw)
                if doc["summary"]["row"]!=i:raise ValueError(f"solver returned wrong row {i}")
                a["summary"]=doc["summary"]
                wb=gzip.compress(raw,compresslevel=6,mtime=0)
                wf=out/f"row{i:04d}.{idx}.{mode}.json.gz"
                atomic(wf,wb)
                a["witness"]=wf.name;a["witness_gzip_sha256"]=digest(wb)
                if doc["summary"]["complete"]:
                    check,receipt=call([sys.executable,str(sources/"n19_replay.py"),str(f)],
                                       max(180,opt.seconds_per_mode))
                    a["replay_exit"]=check
                    a["replay_output"]=receipt[-8000:]
                    if check==0:
                        verdict=json.loads(receipt.strip().splitlines()[-1])
                        if verdict["row"]!=i or verdict["certificate_sha256"]!=digest(raw):
                            raise ValueError(f"invalid replay receipt {i}")
                        row.update(state="verified",mode=mode,witness=wf.name,witness_gzip_sha256=digest(wb),receipt=verdict)
            write_json(recordfile,row)
        if row["state"]=="verified":break
    seen.append(row)
    print(json.dumps({"row":i,"state":row["state"],"mode":row.get("mode"),"attempts":len(row["attempts"])}),flush=True)
summary={"schema":"w67-order19-complete-replay-shard-v1","shard":opt.shard,"shards":opt.shards,
 "expected_rows":ids,"verified":[r["row"] for r in seen if r["state"]=="verified"],
 "unresolved":[r["row"] for r in seen if r["state"]!="verified"],"modes":opt.modes,
 "rows":[{"row":r["row"],"file":f"row{r['row']:04d}.record.json",
          "sha256":digest((out/f"row{r['row']:04d}.record.json").read_bytes())} for r in seen]}
write_json(out/f"shard-{opt.shard:03d}-of-{opt.shards:03d}.json",summary)
sys.exit(0 if len(summary["verified"])==len(ids) else 2)
