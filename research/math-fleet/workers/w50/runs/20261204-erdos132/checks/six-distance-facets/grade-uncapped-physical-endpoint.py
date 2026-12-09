"""Check the unrestricted seven-observer geometry, then one complete signed root."""
from hashlib import sha1,sha256
from pathlib import Path
import importlib.util
import io
import json
import os
import re
import shutil
import subprocess
import sys
import time
import zipfile

project,work,receipt,canonical=[Path(s).resolve() for s in sys.argv[1:5]]
packet=Path(__file__).resolve().parent
for d in [work,receipt,receipt/"logs",receipt/"objects"]:d.mkdir(parents=True,exist_ok=True)
sha=lambda x:sha256(x).hexdigest()
def git(path,*args):return subprocess.check_output(["git","-C",str(path),*args],text=True).strip()
version=subprocess.check_output(["lean","--version"],text=True).strip()
formal=git(project,"rev-parse","HEAD");mathlib=git(project/".lake/packages/mathlib","rev-parse","HEAD")
assert formal=="9097e2f90e66d2f6244209cb1c07f7120d17ec53" and mathlib=="0df444a360eaa60ab8c11dca51a86af692955474" and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
archive=canonical.read_bytes()
assert sha(archive)=="706edf947ac8e101fd9ff395b153d3a2067dc4ea285118fbc0b5e8cb84254585"
target=work/"OMAStatements";target.mkdir(exist_ok=True)
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    for f in z.namelist():
        leaf=Path(f).name
        if "/canonical-object/" in "/"+f and leaf.startswith("S_erdos_132."):
            (target/leaf).write_bytes(z.read(f))
raw=(target/"S_erdos_132.lean").read_bytes()
assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="dbd51d6176978b2a6a89be618e5deb0843295f57"
original=sha((target/"S_erdos_132.olean").read_bytes())
assert original=="4fa760fc73cd06526adfc2413e99a54fb118d65573103aa8f4b50ffa314e48dc"
spec=importlib.util.spec_from_file_location("uncapped_sources",packet/"render-uncapped-physical-endpoint.py")
renderer=importlib.util.module_from_spec(spec);spec.loader.exec_module(renderer)
graph,source,generated=renderer.render(packet,work,receipt)
# The first endpoint measures actual eight-, nine-, and ten-site physical subwords on
# the original canonical theorem. The second instantiates its full positive/signed tables.
endpoints=["UncappedSparseSevenCanonical","UncappedCompleteSevenR08"]
order=[]
def visit(n):
    if n in order:return
    for p in graph[n]:visit(p)
    order.append(n)
for n in endpoints:visit(n)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,project/".lake/build/lib/lean",*sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))])),LEAN_NUM_THREADS="1")
record={"head":git(packet,"rev-parse","HEAD"),"lean":version,"formal":formal,"mathlib":mathlib,"canonical_olean":original,"endpoints":endpoints,"closure":len(order),"modules":{}}
done=record["modules"];start=time.monotonic()
for n in order:
    if time.monotonic()-start>18100:break
    missing=[a for a in graph[n] if not done.get(a,{}).get("accepted")]
    if missing:done[n]={"accepted":False,"blocked":missing,"source_blob":source[n]};continue
    f=work/(n+".lean");raw=f.read_bytes()
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==source[n]
    cmd=["lean","-j1","-s","65536","-M","5200","-o",n+".olean",n+".lean"]
    stock=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    stdout=stock.stdout.decode(errors="replace")
    (receipt/"logs"/(n+".log")).write_bytes(stock.stdout)
    found={k:[x.strip() for x in s.split(",") if x.strip()] for k,s in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout)}
    expected=re.findall(r"^#print axioms (\S+)",raw.decode(),re.M)
    refs={p:done[p]["olean_sha256"] for p in graph[n]}
    ok=stock.returncode==0 and "sorryAx" not in stdout and all(any(a==q or a.endswith("."+q) for a in found) for q in expected) and all(set(xs)<={"propext","Classical.choice","Quot.sound"} for xs in found.values()) and (not n.startswith("Uncapped") or "warning:" not in stdout)
    entry={"source_blob":source[n],"source_sha256":sha(raw),"command":cmd,"exit":stock.returncode,"stdout_sha256":sha(stock.stdout),"axioms":found,"imports":refs,"accepted":ok}
    if ok:
        entry["olean_sha256"]=sha((work/(n+".olean")).read_bytes())
        for suffix in [".lean",".olean",".olean.private",".olean.server"]:
            f=work/(n+suffix)
            if f.is_file():shutil.copyfile(f,receipt/"objects"/f.name)
    print(n,stock.returncode,"PASS" if ok else stdout[:9000],flush=True)
    done[n]=entry
    if len(done)%8==0 or n in endpoints:(receipt/"receipt.json").write_text(json.dumps(record)+"\n")
record["accepted_endpoints"]=[n for n in endpoints if done.get(n,{}).get("accepted")]
(receipt/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
if record["accepted_endpoints"]!=endpoints:raise SystemExit(1)
