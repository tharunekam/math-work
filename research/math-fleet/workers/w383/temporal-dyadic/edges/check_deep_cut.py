"""Serial native kernel check with one immutable receipt per generated predecessor."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess, time

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser()
ap.add_argument("directory",type=Path)
ap.add_argument("names",type=Path)
ap.add_argument("--lean",default="lean")
ap.add_argument("--until",type=int)
ap.add_argument("--resource-retries",type=int,default=3)
args=ap.parse_args()
out=args.directory.resolve()
names=json.loads(args.names.read_text())
for i,name in enumerate(names):
    if args.until is not None and i>=args.until: break
    source=out/(name+".lean")
    olean=out/(name+".olean")
    receipt=out/(name+".receipt.json")
    if receipt.exists() and olean.exists():
        row=json.loads(receipt.read_text())
        if row["exit"]==0 and row["source_sha256"]==sha(source) and row["olean_sha256"]==sha(olean):
            continue
    cmd=[args.lean,"-j1","-M1200","-DwarningAsError=true","-o",olean.name,source.name]
    start=time.monotonic()
    attempts=[]
    for trial in range(args.resource_retries+1):
        begin=time.monotonic()
        p=subprocess.run(cmd,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        attempts.append({"exit":p.returncode,"seconds":round(time.monotonic()-begin,3)})
        if p.returncode!=-9 or trial==args.resource_retries: break
        print(name,"resource kill; retry",trial+1,flush=True)
        time.sleep(min(12,2*(trial+1)))
    diag=p.stdout.decode(errors="replace")
    row={"file":source.name,"source_sha256":sha(source),"command":cmd,"exit":p.returncode,
         "wall_seconds":round(time.monotonic()-start,3),"attempts":attempts,"stdout":diag}
    if not p.returncode:
        row["olean_sha256"]=sha(olean)
        assert "warning:" not in diag and "error:" not in diag, row
    receipt.write_text(json.dumps(row,indent=2)+"\n")
    print(i+1,name,row["exit"],row["wall_seconds"],flush=True)
    if p.returncode: raise SystemExit(diag or "Kernel exited with "+str(p.returncode))
