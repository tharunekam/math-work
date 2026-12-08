"""Generate and validate a full PARI certificate for each residual in the 74-digit shell."""
from ast import literal_eval
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

here=Path(__file__).resolve().parent
src=here/"git/research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208"
out=here/"out/whole-shell-B32-local-pari"
out.mkdir(parents=True,exist_ok=True)
binary=here/"pari/root/usr/bin/gp"
data=here/"pari/root/usr/share/pari"
plan=json.loads((src/"complete-prime-square-B32-candidates/manifest.json").read_bytes())
groups=[]
for part in plan["blocks"]:groups.extend(json.loads((src/"complete-prime-square-B32-candidates"/part).read_bytes()))
assert len(groups)==1433 and len(set(g["p"] for g in groups))==1433
def text_numbers(x):
    if isinstance(x,list):return [text_numbers(v) for v in x]
    return str(x)
def make(i):
    g=groups[i]
    command=[str(binary),"-fq","-s","64M","-D","parisizemax=1G","-D","datadir="+str(data)]
    expr='c=primecert('+g["p"]+');if(type(c)=="t_VEC" && primecertisvalid(c),print("CERT_OK");print(c),print("CERT_FAIL"));quit\n'
    t=time.monotonic()
    p=subprocess.run(command,input=expr.encode(),capture_output=True,timeout=600)
    lines=p.stdout.decode().splitlines()
    if p.returncode or len(lines)!=2 or lines[0]!="CERT_OK":
        raise RuntimeError((i,p.returncode,p.stdout[-2000:],p.stderr[-2000:]))
    c=literal_eval(lines[1]);assert c and str(c[0][0])==g["p"]
    return {"index":i,"prime":g["p"],"displacement":g["D"],"steps":text_numbers(c),"seconds":round(time.monotonic()-t,3)}
if __name__=="__main__":
    threads=int(sys.argv[1]) if len(sys.argv)>1 else 2
    sorted_indices=sorted(range(len(groups)),key=lambda i:(-groups[i]["count"],i))
    with ThreadPoolExecutor(max_workers=threads) as executor:
        for start in range(0,len(groups),16):
            dest=out/f"block-{start//16:03d}.json"
            if dest.exists():continue
            indices=sorted_indices[start:start+16]
            vals=list(executor.map(make,indices))
            assert [v["index"] for v in vals]==indices
            raw=(json.dumps(vals,separators=(",",":"))+"\n").encode()
            dest.with_suffix(".tmp").write_bytes(raw);dest.with_suffix(".tmp").replace(dest)
            print(start,len(vals),sum(groups[i]["count"] for i in indices),sha256(raw).hexdigest(),flush=True)
