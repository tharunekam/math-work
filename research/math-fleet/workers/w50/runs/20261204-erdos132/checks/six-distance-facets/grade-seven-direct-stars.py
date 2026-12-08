"""Kernel-check the direct seven-site roots and every partial rule and seven-pin star."""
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
parity=int(sys.argv[3]);assert parity in (0,1,2)
log["shard"]=parity
data=work/"packet"
paths=["six-pin-banks.json","seven-anchor-word-banks.json","six-pin-pair-direct/sources.txt","seven-star-direct/sources.txt",
       "anchored-five-hue.gram","four-hue-seven.gram","anchored-inclusions.pack","six-pin-single-target-words.txt","six-pin-pair-target-words.txt"]
paths += ["lower-star-lifts/"+name+".json" for name in ("four-site-orbits","stage-4-4","stage-5-4")]
for folder in ["lower-direct","seven-root-direct","seven-star-direct"]:
    paths += [str(p.relative_to(packet)) for p in sorted((packet/folder).glob("*.pack"))]
for path in paths:sync(packet/path,data/path)
for name,path in [("ReflectedSparseCore",finite),("ReflectedGramCore",finite),("PackedSubword",packet),
        ("SixPinRuleCore",packet),("SixPinRuleCensus",packet),("DirectSixNormalization",packet),
        ("PinReducer",packet),("SevenNormalization",packet)]:
    sync(path/(name+".lean"),work/(name+".lean"))
log["generation"]={}
for src in ["make-direct-six-normalization.py","make-seven-direct-stars.py","make-seven-direct-normalization.py"]:
    generator=work/src;sync(packet/src,generator)
    proc=subprocess.run([sys.executable,str(generator),str(data),str(work)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (receipts/(src+".log")).write_bytes(proc.stdout)
    assert proc.returncode==0,proc.stdout
    log["generation"][src]=json.loads(proc.stdout)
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
def chosen(p,pattern):
    return int(re.match(pattern,p.stem).group(1))%3==parity
def batch(packetPattern,regular):
    return sorted(p.stem for p in work.glob(packetPattern) if chosen(p,regular))
seven=r"SevenDirectR(\d+)";norm=r"SevenNormR(\d+)"
layers=[["ReflectedSparseCore"],["ReflectedGramCore"],["PackedSubword"],["DirectSixNormalization","SixPinRuleCore"],
        ["SixPinRuleCensus","SevenNormalization"]+sorted(p.stem for p in work.glob("DirectWordLeaf*.lean")),
        ["PinReducer","DirectSignedShapeIndex"],["SevenDirectRanges","SevenDirectWordIndex"],
        batch("SevenNormR*Page*.lean",norm)+batch("SevenDirectR*Rules*.lean",seven),
        batch("SevenNormR*Layout.lean",norm)+batch("SevenDirectR*Layout.lean",seven),
        batch("SevenDirectR*Scan*.lean",seven),batch("SevenDirectR*All.lean",seven)]
assert len(layers[-1])==12 and len(layers[-2])==156 and len(batch("SevenNormR*Layout.lean",norm))==37
assert log["generation"]["make-seven-direct-stars.py"]["raw_stars"]==2812500
assert log["generation"]["make-seven-direct-normalization.py"]["rows"]==454656
for layer in layers:
    if not grade(layer):sys.exit(1)
