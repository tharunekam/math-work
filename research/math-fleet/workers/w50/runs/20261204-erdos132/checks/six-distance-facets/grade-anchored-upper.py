"""Check upper Gram records together with every packed edge embedding."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys

work_name, receipt_name = sys.argv[1:]
phase="anchored-upper"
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
for name,folder in [("ReflectedSparseCore",finite),("ReflectedGramCore",finite),
                    ("SevenAnchorPairs",packet),("PackedSubword",packet),("AnchorObstructions",packet)]:
    (work/(name+".lean")).write_bytes(committed(folder/(name+".lean")))
inputs = ["make-anchored-upper-pages.py","anchored-five-hue.gram","anchored-inclusions.pack"]
for filename in inputs:
    (work/filename).write_bytes(committed(packet/filename))
record["packet_blobs"] = {filename:blob((work/filename).read_bytes()) for filename in inputs}
result = subprocess.run([sys.executable,str(work/inputs[0]),str(work/inputs[1]),str(work/inputs[2]),str(work)],
                        check=True,stdout=subprocess.PIPE)
(receipts/"enumerator.log").write_bytes(result.stdout)
pair_table = group(["SevenAnchorPairs"])
base = group(["ReflectedSparseCore"]) and group(["ReflectedGramCore"]) and group(["PackedSubword"]) and group(["AnchorObstructions"])
pages = sorted(f.stem for f in work.glob("AnchorObstructionPage*.lean"))
assert len(pages) == 48
def grade_pages():
    passed = True
    for k in range(0, len(pages), 4):
        passed = group(pages[k:k+4], 2) and passed
    return passed
upper = base and grade_pages() and group(["AnchorObstructionAll"])
assert pair_table and upper
