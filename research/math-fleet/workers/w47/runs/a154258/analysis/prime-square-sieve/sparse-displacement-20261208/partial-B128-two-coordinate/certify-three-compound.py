"""Construct and replay original PARI certificates for three two-coordinate residuals."""
import ast
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

manifest=Path(sys.argv[1])
out=Path(sys.argv[2])
out.mkdir(parents=True,exist_ok=True)
gp=Path(sys.argv[3]).resolve()
data=Path(sys.argv[4]).resolve()
record=json.loads(manifest.read_bytes())
root=int(record["root"])
fib=[0,1]
while fib[-1]<=root*root+2*root:
    fib.append(fib[-1]+fib[-2])
def strings(value):
    return [strings(x) for x in value] if isinstance(value,list) else str(value)
for row in [record["rows"][0],record["rows"][32],record["rows"][64]]:
    path=out/("compound-"+str(row["row"]).zfill(5)+".json")
    if path.is_file():
        continue
    i,j=row["given"];s,t=row["other"]
    p=int(row["screened"]);u=int(row["u"])
    assert min(i,j,s,t)>=2 and i!=s and j!=t and 0<u<=2*root
    assert (fib[i]%2 or fib[j]%2) and (fib[s]%2 or fib[t]%2)
    assert u==fib[i]+fib[j]**2 and root*root+u==p+fib[s]+fib[t]**2 and p!=root*root
    cmd=[str(gp),"-fq","-s","48M","-D","parisizemax=384M","-D","datadir="+str(data)]
    before=time.monotonic()
    proc=subprocess.run(cmd,input=f'c=primecert({p});if(type(c)=="t_VEC"&&primecertisvalid(c),print("VALID");print(c),error("invalid"));quit\n'.encode(),capture_output=True,check=True,timeout=3600)
    lines=proc.stdout.decode().splitlines()
    if len(lines)!=2 or lines[0]!="VALID": raise ValueError((lines[:1],proc.stderr[-500:]))
    steps=ast.literal_eval(lines[1])
    assert steps[0][0]==p
    replay=subprocess.run(cmd,input=f'if(primecertisvalid({lines[1]}),print("REPLAY"),error("invalid reimport"));quit\n'.encode(),capture_output=True,check=True,timeout=1800)
    assert replay.stdout==b"REPLAY\n" and not replay.stderr
    result={"root":str(root),"given":[i,j],"other":[s,t],"offset":str(u),"prime":str(p),"row":row["row"],"steps":strings(steps),"generation_exit":proc.returncode,"reimport_exit":replay.returncode,"reimport_stdout":replay.stdout.decode(),"seconds":round(time.monotonic()-before,3)}
    tmp=path.with_suffix(".tmp");tmp.write_text(json.dumps(result,separators=(",",":"))+"\n");tmp.replace(path)
    print(path.name,len(steps),hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
