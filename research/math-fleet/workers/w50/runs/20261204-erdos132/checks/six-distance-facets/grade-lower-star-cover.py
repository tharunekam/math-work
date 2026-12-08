"""Grade the unconditional four-site root and all elementary lower extensions through six sites."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys

phase, work_name, receipt_name = sys.argv[1:]
assert phase in ("base","six")
packet=Path(__file__).resolve().parent
finite=packet.parents[1]/"finite"
work=Path(work_name).resolve()
receipts=Path(receipt_name).resolve()
work.mkdir(parents=True,exist_ok=True)
receipts.mkdir(parents=True,exist_ok=True)
digest=lambda b:sha256(b).hexdigest()
def git(cwd,*args):
    return subprocess.check_output(["git","-C",str(cwd),*args],text=True).strip()
def blob(b):return sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def committed(src):
    oid=git(src.parent,"rev-parse","HEAD:./"+src.name)
    raw=subprocess.check_output(["git","-C",str(src.parent),"cat-file","blob",oid])
    assert blob(raw)==oid
    return raw
lean=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
paths=[work]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="1")
record={"phase":phase,"lean":lean,"worker_commit":git(packet,"rev-parse","HEAD"),"modules":{}}
def compile_one(name):
    src=work/(name+".lean")
    body=src.read_bytes();cmd=["lean","-j1","-s","65536","-o",name+".olean",src.name]
    p=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (receipts/(name+".log")).write_bytes(p.stdout)
    out=p.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
    item={"command":cmd,"input_blob":blob(body),"source_sha256":digest(body),"stdout_sha256":digest(p.stdout),"exit_status":p.returncode}
    if p.returncode==0:
        audits={n:[ax.strip() for ax in axes.split(",") if ax.strip()] for n,axes in
            re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out,re.M)}
        names={s.split()[2] for s in body.decode().splitlines() if s.startswith("#print axioms ")}
        assert names<=set(audits),(name,names-set(audits))
        assert all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in audits.values())
        assert not re.search(r"\b(sorryAx|native_decide|sorry|admit)\b",out)
        item.update(axioms=audits,olean_sha256=digest((work/(name+".olean")).read_bytes()),
                    warnings=[s for s in out.splitlines() if "warning:" in s])
        dst=receipts/"objects";dst.mkdir(exist_ok=True)
        for file in work.glob(name+".*"):
            if file.is_file():shutil.copyfile(file,dst/file.name)
    print("+"," ".join(cmd),flush=True);print(out,flush=True);print("EXIT",p.returncode,name,flush=True)
    return name,item
def group(names,jobs=1):
    if jobs>1:
        with ThreadPoolExecutor(max_workers=jobs) as executor:items=list(executor.map(compile_one,names))
    else:items=list(map(compile_one,names))
    record["modules"].update(items)
    (receipts/"receipt.json").write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    return all(x["exit_status"]==0 and not x.get("warnings") for _,x in items)
for name,folder in [("ReflectedSparseCore",finite),("ReflectedGramCore",finite),("PackedSubword",packet),
                    ("SixRootMasks",packet),("LowerRootMasks",packet),("FourSiteRoots",packet)]:
    (work/(name+".lean")).write_bytes(committed(folder/(name+".lean")))
generator=work/"make-lower-star-kernel-pages.py"
generator.write_bytes(committed(packet/generator.name))
data=work/"lower-star-lifts";data.mkdir(exist_ok=True)
data_source=packet/"lower-star-lifts"
inputs=["normalized-headers.json","four-site-orbits.json",*[f"stage-{s}.{ext}" for s in ("4-4","4-5","5-4") for ext in ("json","lifts")]]
for filename in inputs:
    (data/filename).write_bytes(committed(data_source/filename))
record["packet_blobs"]={filename:blob((data/filename).read_bytes()) for filename in inputs}
record["generator_blob"]=blob(generator.read_bytes())
process=subprocess.run([sys.executable,str(generator),str(data),str(work)],check=True,stdout=subprocess.PIPE)
(receipts/"enumerator.log").write_bytes(process.stdout)
plan=json.loads((work/"plan.json").read_text(encoding="utf8"))
prefix=["ReflectedSparseCore","ReflectedGramCore","PackedSubword","SixRootMasks","LowerRootMasks","FourSiteRoots"]
core=all(group([name]) for name in prefix)
def gradeStage(name):
    p=plan[name]
    if not group([p["table"]]):return False
    ok=True
    for i in range(0,len(p["pages"]),4):
        ok=group(p["pages"][i:i+4],2) and ok
    return ok and group([p["join"]])
stages=["FourRaw4","FourRaw5","LowerStage44","LowerStage45"] if phase=="base" else ["LowerStage54"]
result=core
if result:
    for name in stages:
        result=gradeStage(name) and result
assert result
