"""Measure four concrete closed kernel checks after validating the native compiler release."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

here=Path.cwd()
directory="research/math-fleet/workers/w9061635/verification/record-upper-bounds/level27-arithmetic/kernel-pilot"
source=here/"worker"/directory
out=here/"results"/"prefix-pilot"
out.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
rows={}
def save():
    (out/"receipts.json").write_text(json.dumps(rows,indent=2)+"\n")
def checkpoint(name):
    repo=here/"evidence"
    rel=Path(directory)/"native"/os.environ["GITHUB_RUN_ID"]
    dest=repo/rel
    dest.mkdir(parents=True,exist_ok=True)
    for f in [out/"receipts.json",out/(name+".log")]:
        if f.exists(): shutil.copyfile(f,dest/f.name)
    run=lambda *args,check=True:subprocess.run(args,cwd=repo,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=check)
    run("git","add","--",rel.as_posix())
    if run("git","diff","--cached","--quiet",check=False).returncode==0:return
    run("git","commit","-m","A059958(26): checkpoint "+name+" measured native kernel verdict")
    for _ in range(4):
        if run("git","pull","--rebase","--no-tags","origin","research/math-fleet/w9061635",check=False).returncode==0 and run("git","push","origin","HEAD:refs/heads/research/math-fleet/w9061635",check=False).returncode==0:return
    print("Remote checkpoint pending. The native artifact preserves the same files.",flush=True)
for n,cases in [("PrefixPilotCore",0),("PrefixPilot30000",0),("PrefixPilot1000",107),("PrefixPilot666",478),("PrefixPilot0",35979)]:
    if n=="PrefixPilot0":
        observed=rows["PrefixPilot666"]
        if observed["exit"] or observed["seconds"]*cases/478>1500:
            rows[n]={"status":"deferred","reason":"The preceding kernel sample exceeded the measured 25-minute single-case budget."}
            save()
            checkpoint(n)
            break
    src=source/(n+".lean")
    shutil.copyfile(src,out/src.name)
    cmd=["lean","-j1","-DElab.async=false","-M5200","-DwarningAsError=true","-o",n+".olean",src.name]
    started=time.monotonic()
    with (out/(n+".log")).open("wb") as stream:
        try:
            cp=subprocess.run(cmd,cwd=out,env=dict(os.environ,LEAN_PATH=str(out),LEAN_NUM_THREADS="1"),stdout=stream,stderr=subprocess.STDOUT,timeout=1550 if n=="PrefixPilot0" else 480)
            code=cp.returncode
        except subprocess.TimeoutExpired:
            code=124
    log=(out/(n+".log")).read_bytes()
    text=log.decode("utf-8","replace")
    matches=re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms",text)
    axioms={v.strip() for group in matches for v in group.split(",") if v.strip()}
    obj=out/(n+".olean")
    ok=code==0 and obj.is_file() and (n=="PrefixPilotCore" or (len(matches)==1 and not axioms))
    rows[n]={"command":cmd,"source":os.environ["MATH_SOURCE_PIN"],"version":version,"exit":code,"status":"passed" if ok else "failed",
      "seconds":round(time.monotonic()-started,3),"representatives":cases,"axioms":sorted(axioms),"stdout":text,"source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
      "object_sha256":hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    save()
    checkpoint(n)
    print(n,rows[n],flush=True)
    if not ok:raise SystemExit(1)
