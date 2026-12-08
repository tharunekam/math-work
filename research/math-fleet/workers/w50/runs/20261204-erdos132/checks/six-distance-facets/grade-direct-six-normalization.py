"""Kernel-check every physical site/hue injection for the small four-colour roots."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
from pathlib import Path
import json, os, re, shutil, subprocess, sys

packet=Path(__file__).resolve().parent
finite=packet.parents[1]/"finite"
work=Path(sys.argv[1]).resolve();work.mkdir(parents=True,exist_ok=True)
receipts=Path(sys.argv[2]).resolve();receipts.mkdir(parents=True,exist_ok=True)
objects=receipts/"objects";objects.mkdir(exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(work),LEAN_NUM_THREADS="1")
def blob(body):
    return sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()
def sha(body):
    return sha256(body).hexdigest()
def git(path,*args):
    return subprocess.check_output(["git","-C",str(path),*args],text=True).strip()
def original(path):
    oid=git(path.parent,"rev-parse","HEAD:./"+path.name)
    body=subprocess.check_output(["git","-C",str(path.parent),"cat-file","blob",oid])
    assert blob(body)==oid
    return body
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
log={"worker_commit":git(packet,"rev-parse","HEAD"),"compiler":version,"input_blobs":{},"modules":{}}
def sync(path,into):
    body=original(path);into.parent.mkdir(parents=True,exist_ok=True);into.write_bytes(body)
    log["input_blobs"][str(path.relative_to(packet) if path.is_relative_to(packet) else path.name)]=blob(body)
parity=int(sys.argv[3]);assert parity in (0,1)
log["parity"]=parity
data=work/"packet"
paths=["six-pin-banks.json","six-pin-pair-direct/sources.txt","four-hue-seven.gram"]
paths += ["lower-star-lifts/"+name+".json" for name in ("four-site-orbits","stage-4-4","stage-5-4")]
paths += [str(p.relative_to(packet)) for p in sorted((packet/"lower-direct").glob("*.pack"))]
for path in paths:sync(packet/path,data/path)
for name,path in [("ReflectedSparseCore",finite),("ReflectedGramCore",finite),("PackedSubword",packet),("DirectSixNormalization",packet)]:
    sync(path/(name+".lean"),work/(name+".lean"))
generator=work/"make-direct-six-normalization.py";sync(packet/generator.name,generator)
generation=subprocess.run([sys.executable,str(generator),str(data),str(work)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(receipts/"generator.log").write_bytes(generation.stdout)
assert generation.returncode==0,generation.stdout
log["generation"]=json.loads(generation.stdout)
def build(name):
    path=work/(name+".lean");raw=path.read_bytes()
    names={l.split()[2] for l in raw.decode().splitlines() if l.startswith("#print axioms ")}
    cmd=["lean","-j1","-s","65536","-o",name+".olean",name+".lean"]
    proc=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=proc.stdout.decode("utf8",errors="replace").replace("\r\n","\n")
    (receipts/(name+".log")).write_bytes(proc.stdout)
    audits={n:[ax.strip() for ax in axes.split(",") if ax.strip()] for n,axes in re.findall(
        r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out,re.M)}
    ok=(proc.returncode==0 and names<=set(audits) and all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in audits.values())
        and not re.search(r"\b(sorryAx|native_decide|admit|sorry)\b|warning:",out))
    item={"cmd":cmd,"source_blob":blob(raw),"stdout_sha256":sha(proc.stdout),"exit":proc.returncode,"accepted":bool(ok),"axioms":audits}
    if proc.returncode==0:
        item["olean_sha256"]=sha((work/(name+".olean")).read_bytes())
        for f in work.glob(name+".*"):
            if f.is_file():shutil.copyfile(f,objects/f.name)
    print(f"{name} exit={proc.returncode} accepted={ok}",flush=True)
    if not ok:print(out[:16000],flush=True)
    return name,item
def grade(names,threads=3):
    complete=True
    for start in range(0,len(names),15):
        batch=names[start:start+15]
        with ThreadPoolExecutor(max_workers=threads) as ex:results=list(ex.map(build,batch))
        log["modules"].update(results)
        (receipts/"receipt.json").write_text(json.dumps(log,indent=2)+"\n",encoding="utf8")
        complete=complete and all(item["accepted"] for _,item in results)
    return complete
def chosen(p):
    found=re.match(r"DirectStep([456])R(\d+)",p.stem)
    return int(found.group(2))%2==parity
layers=[["ReflectedSparseCore"],["ReflectedGramCore"],["PackedSubword"],["DirectSixNormalization"],
        sorted(p.stem for p in work.glob("DirectWordLeaf*.lean")),["DirectSignedShapeIndex"],
        ["DirectCatalogue4","DirectCatalogue5","DirectCatalogue6"],
        sorted(p.stem for p in work.glob("DirectStep*Page*.lean") if chosen(p)),
        sorted(p.stem for p in work.glob("DirectStep*Layout.lean") if chosen(p))]
assert log["generation"]["rows"]==284928 and log["generation"]["signed_sources"]==5069
assert len(layers[-1])==(147 if parity==0 else 144)
for layer in layers:
    if not grade(layer):sys.exit(1)
