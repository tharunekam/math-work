"""Verify each original target in one consecutive interval of prime roots."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request

HERE=Path(__file__).resolve().parent
SOURCES=HERE.parent/"independent-shell-2000001-2100000"
MANIFEST=json.loads((HERE/"manifest.json").read_bytes())
OUT=Path("result")
OUT.mkdir(exist_ok=True)

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

def checked(command):
    args=list(map(str,command))
    proc=subprocess.run(args,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(proc.stdout,flush=True)
    proc.check_returncode()
    return {"command":args,"stdout":proc.stdout,"exit":proc.returncode}

def persist(name, data):
    branch="research/math-fleet/w47"
    url="https://api.github.com/repos/tharunekam/math-work/contents/research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/complete-shells-through-3200000/"+name
    headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"Accept":"application/vnd.github+json"}
    for attempt in range(10):
        try:
            try:
                req=urllib.request.Request(url+"?ref=research%2Fmath-fleet%2Fw47",headers=headers)
                with urllib.request.urlopen(req,timeout=60) as resp: previous=json.load(resp)
                if base64.b64decode(previous["content"])==data: return
                raise ValueError("different verified receipt already present")
            except urllib.error.HTTPError as exc:
                if exc.code!=404: raise
            body=json.dumps({"branch":branch,"message":"A154258: verify every H2 input in "+name,"content":base64.b64encode(data).decode()}).encode()
            req=urllib.request.Request(url,data=body,headers=headers,method="PUT")
            with urllib.request.urlopen(req,timeout=60) as resp: json.load(resp)
            return
        except urllib.error.HTTPError as exc:
            if exc.code not in (409,422,429,500,502,503,504): raise
            time.sleep(2+attempt)
    raise RuntimeError("receipt upload retry exhausted")

row=MANIFEST["shards"][int(sys.argv[1])]
lo,hi=row["lo"],row["hi"]
logs=[]
for name,libs in [("scan",[]),("cert",[]),("verify",["-lgmpxx","-lgmp"])]:
    src=SOURCES/(name+".cpp")
    assert digest(src)==MANIFEST["source_sha256"][src.name]
    logs.append(checked(["g++","-O3","-std=c++17",src,*libs,"-o",OUT/name]))
w,c=OUT/"witnesses.txt",OUT/"lucas.txt"
logs.append(checked([OUT/"scan",lo,hi,w]))
logs.append(checked([OUT/"cert",w,c]))
logs.append(checked([OUT/"verify",lo,hi,w,c]))
match=re.fullmatch(r"Lucas nodes (\d+); roots (\d+); targets (\d+); below (\d+); above (\d+); maxdist (\d+); root (\d+); shift (\d+); prime (\d+)\s*",logs[-1]["stdout"])
assert match
nodes,roots,targets,below,above,maxdist,root,shift,prime=map(int,match.groups())
assert roots==row["roots"] and targets==row["originals"] and below+above==targets
rec=dict(inputs=row,logs=logs,compiler=checked(["g++","--version"]),nodes=nodes,roots=roots,targets=targets,below=below,above=above,max_distance=maxdist,extreme=[root,shift,prime],source_commit=os.environ["SOURCE_PIN"],original_source=MANIFEST["source_commit"],github_run=os.environ["GITHUB_RUN_ID"],sha256={f.name:digest(f) for f in (w,c)},exit=0)
name=f"proved-{lo}-{hi}.json"
data=(json.dumps(rec,indent=2,sort_keys=True)+"\n").encode()
(OUT/name).write_bytes(data)
persist(name,data)
for file in (w,c): checked(["zstd","-T2","-5","--rm",file])
