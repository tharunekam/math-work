"""Check every possible single star at the eleven-site five-distance boundary."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys

work_name, receipt_name = sys.argv[1:]
phase="single-star-prefix"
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
finite_modules=["ReflectedSparseCore","ReflectedGramCore"]
packet_modules=["PackedSubword","SevenAnchorPairs","SixRootMasks","SingleStarPrefix","SingleStarFive","FiniteObservedPalettes","SingleStarTerminals"]
for name in finite_modules+packet_modules:
    folder=finite if name in finite_modules else packet
    (work/(name+".lean")).write_bytes(committed(folder/(name+".lean")))
inputs=["seven-anchor-word-banks.json","single-star-four-pin-masks.json","single-star-orders.json","single-star-five-headers.json",
        "single-star-four-pin-embeddings.pack","four-hue-seven.gram","anchored-five-hue.gram"]
data=work/"input";data.mkdir(exist_ok=True)
for name in inputs:(data/name).write_bytes(committed(packet/name))
generator=work/"make-single-star-kernel-pages.py"
generator.write_bytes(committed(packet/generator.name))
record["packet_blobs"]={f:blob((data/f).read_bytes()) for f in inputs}
record["generator_blob"]=blob(generator.read_bytes())
runner=subprocess.run([sys.executable,str(generator),str(data),str(work)],check=True,stdout=subprocess.PIPE)
(receipts/"enumerator.log").write_bytes(runner.stdout)
plan=json.loads((work/"plan.json").read_text(encoding="utf8"))
def gradePages(names):
    ok=True
    for j in range(0,len(names),4):
        ok=group(names[j:j+4],2) and ok
    return ok
base=all(group([n]) for n in finite_modules+["PackedSubword","SixRootMasks","SingleStarPrefix","SingleStarFive","SingleStarTerminals","SingleStarTables"])
aux=group(["SevenAnchorPairs"]) and base
palette=base and group(["FiniteObservedPalettes"])
mask=base and gradePages(plan["models"]) and group(["SingleModelAll"])
pieces=base and gradePages(plan["pieces"])
prefix=aux and gradePages(plan["prefix"])
leaves=prefix and pieces and gradePages(plan["terminals"])
classes=leaves and gradePages(plan["cases"])
assert palette and mask and classes and group(["SingleStarComplete"])
