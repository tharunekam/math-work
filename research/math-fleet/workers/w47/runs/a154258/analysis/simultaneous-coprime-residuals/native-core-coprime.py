"""Compile an exact coprime-residual classification and retain per-module source and kernel receipts."""

import concurrent.futures
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


origin, build = map(lambda a: Path(a).resolve(), sys.argv[1:3])
lean = Path(sys.argv[3]).resolve()
k=int(sys.argv[4])
assert k in (7,8)
build.mkdir(parents=True, exist_ok=True)
receipts = build / "receipts"
receipts.mkdir(exist_ok=True)
os.chdir(build)
for name in ["CoreResidueCover", "CoreResidualArithmetic", "CoreCandidateCatalog", "CoreDirectCoprimeRows",
             "CorePigeon", "CoreSmallObstruction", f"CoreSharp{k}", f"CoreExact{k}", f"Core{k}Coprime", "CheckedRanges",
             "BitResidueCover", "CoreFromClear"]:
    shutil.copyfile(origin / (name + ".lean"), build / (name + ".lean"))
for script, args in [
    ("generate-residue-instances.py", [origin / "descending-residue-trees.json", build]),
    ("generate-core-coprime.py", [origin / "descending-residue-trees.json", build]),
    ("split-direct-rows.py", [str(k), build, build]),
    ("split-core-sharp.py", [origin / f"CoreSharp{k}.lean", build]),
]:
    subprocess.run([sys.executable, "-I", str(origin/script), *map(str,args)],check=True)
if k==8:
    for name,args in [("generate-bit-residue.py",[origin / "descending-residue-trees.json",build]),("connect-directed-covers.py",[build])]:
        subprocess.run([sys.executable,"-I",str(origin/name),*map(str,args)],check=True)
env = dict(os.environ)
env["LEAN_PATH"] = str(build) + ":" + env.get("LEAN_PATH","")
version = subprocess.check_output([lean,"--version"],env=env,text=True).strip()
assert "4.33.1" in version and "819816b2e0a3" in version
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def accepted(unit):
    src=build/(unit+".lean")
    obj=build/(unit+".olean")
    prev=receipts/(unit+".json")
    if not (src.is_file() and obj.is_file() and prev.is_file()):return False
    r=json.loads(prev.read_text())
    if r.get("exit")!=0 or sha(src)!=r.get("sourceSHA256") or obj.stat().st_size<=1000:return False
    if obj.open("rb").read(5)!=b"olean" or sha(obj)!=r.get("oleanSHA256"):return False
    for dep,h in r["localImports"].items():
        if not (build/(dep+".olean")).is_file() or sha(build/(dep+".olean"))!=h:return False
    return True

def unitcheck(unit):
    if accepted(unit):return
    src=build/(unit+".lean")
    source_hash=sha(src)
    deps={}
    for line in src.read_text().splitlines():
        w=line.split()
        if len(w)>=2 and w[-2]=='import' and (build/(w[-1]+'.lean')).is_file():
            deps[w[-1]]=sha(build/(w[-1]+'.olean'))
    attempts=[]
    attempt=0
    while True:
        with tempfile.TemporaryDirectory(dir=build,prefix="kernel-") as t:
            tmp=Path(t);ofile=tmp/(unit+".olean")
            cmd=[str(lean),"-j1","--root=.","-DautoImplicit=false","-o",str(ofile),src.name]
            start=time.monotonic()
            r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env)
            elapsed=round(time.monotonic()-start,3)
            attempts.append({"exit":r.returncode,"seconds":elapsed})
            rec={"unit":unit,"lean":version,"sourceSHA256":source_hash,"localImports":deps,"command":cmd,
                 "exit":r.returncode,"stdout":r.stdout,"attempts":attempts,
                 "utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}
            valid=r.returncode==0 and ofile.is_file() and ofile.stat().st_size>1000 and ofile.open("rb").read(5)==b"olean"
            if valid and not any(t in r.stdout for t in ["warning:","error:","sorryAx"]) and source_hash==sha(src):
                rec.update({"bytes":ofile.stat().st_size,"oleanSHA256":sha(ofile)})
                for f in sorted(tmp.iterdir(),key=lambda f:f==ofile):os.replace(f,build/f.name)
                data=receipts/(unit+".json.tmp");data.write_text(json.dumps(rec,indent=2)+"\n");os.replace(data,receipts/(unit+".json"))
                print(unit,elapsed,r.stdout.strip()[:230],flush=True)
                return
            (receipts/(unit+".last-failure.json")).write_text(json.dumps(rec,indent=2)+"\n")
            if r.returncode!=-9:
                if r.returncode==0 and not valid:
                    raise RuntimeError(unit+" exited without a valid object in "+str(tmp)+"; available bytes="+str(shutil.disk_usage(build).free))
                raise RuntimeError(unit+" "+r.stdout[:1600])
        attempt+=1
        time.sleep(min(60,2+4*attempt))

def available():
    with open('/proc/meminfo') as f:
        return int(next(line for line in f if line.startswith('MemAvailable:')).split()[1])

def group(units):
    units=iter(units)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        running=set()
        exhausted=False
        while running or not exhausted:
            limit=3 if available()>3800000 else 2 if available()>2400000 else 1
            while not exhausted and len(running)<limit:
                try:u=next(units)
                except StopIteration:exhausted=True;break
                running.add(pool.submit(unitcheck,u))
            if running:
                done,running=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
                for f in done:f.result()

unitcheck("CoreResidueCover")
group(["CheckedRanges","CoreResidualArithmetic","CorePigeon"])
unitcheck("CoreCandidateCatalog");unitcheck("CoreDirectCoprimeRows")
unitcheck("CoreSmallObstruction")
if k==7:
    group(["Catalog7Parity0Graph","Catalog7Parity1Graph"])
else:
    group(["CoreFromClear","BitResidueCover"])
    for parity in [1,0]:
        ns=f"Catalog8Parity{parity}"
        unitcheck(ns+"Data");unitcheck(ns+"Index")
        dag=(build/f"bit-8-{parity}-order.txt").read_text().splitlines()
        unitcheck(dag[0]);group(dag[1:-1]);unitcheck(dag[-1])
for parity in [1,0]:
    order=(build/f"core-{k}-{parity}-order.txt").read_text().splitlines()
    unitcheck(order[0]);group(order[1:-1]);unitcheck(order[-1])
small=(build/f"core-small-{k}-order.txt").read_text().splitlines()
unitcheck(small[0]);group([u for u in small if "Part" in u])
group([u for u in small if "Rows" in u and "Part" not in u]);unitcheck(small[-1])
unitcheck(f"Core{k}Coprime")
sharp=(build/f"CoreSharp{k}-order.txt").read_text().splitlines()
unitcheck(sharp[0]);group(sharp[1:-1]);unitcheck(sharp[-1])
unitcheck(f"CoreExact{k}")
