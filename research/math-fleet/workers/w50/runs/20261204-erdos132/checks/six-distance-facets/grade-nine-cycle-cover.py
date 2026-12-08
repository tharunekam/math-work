"""Grade the nine-cycle finite cover and six geometric exclusions with stock Lean."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys

phase, project_name, work_name, receipt_name = sys.argv[1:]
packet=Path(__file__).resolve().parent
finite=packet.parents[1]/"finite"
project=Path(project_name).resolve()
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
if phase=="geometry":
    assert git(project,"rev-parse","HEAD")=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    ml=git(project/".lake/packages/mathlib","rev-parse","HEAD")
    assert ml=="0df444a360eaa60ab8c11dca51a86af692955474"
    paths += [project/".lake/build/lib/lean",*sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))]
else: assert phase=="coverage"
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS="1")
record={"phase":phase,"lean":lean,"worker_commit":git(packet,"rev-parse","HEAD"),"modules":{}}
if phase=="geometry":record["mathlib"]=ml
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
    return all(x["exit_status"]==0 for _,x in items)
for name,path in [("ReflectedSparseCore",finite),("ReflectedGramCore",finite),("NineCycleGramCertificates",packet),
                  ("NineCycleCoverCore",packet),("PlanarGram",finite),("NineCyclePhysical",packet)]:
    (work/(name+".lean")).write_bytes(committed(path/(name+".lean")))
base=group(["ReflectedSparseCore"]) and group(["ReflectedGramCore"])
if phase=="coverage":
    gen=work/"make-nine-cycle-coverage.mjs";gen.write_bytes(committed(packet/gen.name))
    p=subprocess.run(["node",str(gen),str(work)],check=True,stdout=subprocess.PIPE)
    (receipts/"enumerator.log").write_bytes(p.stdout)
    direct=base and group(["NineCycleGramCertificates"])
    core=group(["NineCycleCoverCore"])
    pages=["NineCycleRows"+str(i).zfill(2) for i in range(64)]
    complete=core and group(pages,2) and group(["NineCycleComplete"])
    assert direct and complete
else:
    geometry=group(["PlanarGram"])
    assert base and geometry and group(["NineCyclePhysical"])
