"""Run every unrestricted one-, two-, and three-observer route through the stock kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile

packet=Path(__file__).resolve().parent
work,receipt_dir=map(lambda p:Path(p).resolve(),sys.argv[1:])
work.mkdir(parents=True,exist_ok=True)
receipt_dir.mkdir(parents=True,exist_ok=True)
release=subprocess.check_output(["lean","--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in release
revision=subprocess.check_output(["git","-C",str(packet),"rev-parse","HEAD"],text=True).strip()

def imports_from_archive(stem,expected,wanted):
    src=packet/(stem+".tar.gz")
    assert sha256(src.read_bytes()).hexdigest()==expected
    with tarfile.open(src) as tar:
        for n in wanted:
            member="sources/"+n+".lean"
            text=tar.extractfile(member).read()
            original=json.loads(tar.extractfile("receipts/"+n+".json").read())
            assert sha256(text).hexdigest()==original["source_sha256"] and original["accepted"]
            (work/(n+".lean")).write_bytes(text)

bases=[f"UncappedSevenTable{n:02}Data" for n in range(36)]
imports_from_archive("uncapped-seven-terminal-stock","40fec0100d859294ca8c701799c3dfeca8a15c5f285ea129567b518d99a06629",["UncappedSevenFinish",*bases])
imports_from_archive("uncapped-seven-frequency-budget-stock","eacef45e06578260964087f60af8cf001f99f6bbc45ddcbb52a4c3acd25d4797",["UncappedFrequencyBudget"])
for n in ["UncappedObserverRegistration","UncappedObserverBudget"]:
    shutil.copyfile(packet/(n+".lean"),work/(n+".lean"))
script="""const fs=require('node:fs'),path=require('node:path'),p=process.argv[1],o=process.argv[2],bank=JSON.parse(fs.readFileSync(path.join(p,'seven-anchor-word-banks.json'))),report=require(path.join(p,'check-eleven-sparse-seven-four-hue.js'))(bank,true);
const basic=require(path.join(p,'render-uncapped-observer-registration.js')).render(report,o),histogramModules=require(path.join(p,'render-uncapped-registration-histograms.js'))(bank,report,o);
fs.writeFileSync(path.join(o,'counts.json'),JSON.stringify({...basic,histogramModules}));"""
subprocess.run(["node","-e",script,str(packet),str(work)],check=True)
counts=json.loads((work/"counts.json").read_text())
assert [counts[k] for k in ["observedTriangles","retained","signed","budgeted","differentHistograms"]]==[13925,820,447,12658,810]
core=(work/"UncappedRegistrationSchedule.txt").read_text().split()
hist=(work/"UncappedHistBudgetSchedule.txt").read_text().split()
schedule=list(dict.fromkeys(["UncappedSevenFinish","UncappedFrequencyBudget","UncappedObserverRegistration","UncappedObserverBudget",*bases,*core,*hist]))
receipt={"revision":revision,"lean":release,"counts":counts,"modules":{}}
env=dict(os.environ,LEAN_PATH=str(work),MALLOC_ARENA_MAX="2",LEAN_NUM_THREADS="1")
for n in schedule:
    src=work/(n+".lean");body=src.read_text(encoding="utf-8");raw=src.read_bytes()
    deps=[x for x in re.findall(r"^(?:public )?import (\w+)$",body,re.M) if (work/(x+".lean")).is_file()]
    failed=[d for d in deps if not receipt["modules"].get(d,{}).get("accepted")]
    if failed:
        receipt["modules"][n]={"accepted":False,"blocked":failed,"source_sha256":sha256(raw).hexdigest()}
    else:
        cmd=["lean","-j1","-M","1800","-s","8192","-o",n+".olean",n+".lean"]
        r=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        stdout=r.stdout.decode(errors="replace")
        output={a:[v.strip() for v in b.split(",") if v.strip()] for a,b in re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout)}
        expected=re.findall(r"^#print axioms (\S+)",body,re.M)
        ok=r.returncode==0 and all(any(q==a or a.endswith("."+q) for a in output) for q in expected) and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in output.values()) and "warning:" not in stdout and "sorryAx" not in stdout
        info={"exit":r.returncode,"command":cmd,"source_sha256":sha256(raw).hexdigest(),"stdout_sha256":sha256(r.stdout).hexdigest(),"axioms":output,"accepted":ok}
        receipt["modules"][n]=info;(receipt_dir/(n+".stdout")).write_bytes(r.stdout)
        if ok: info["olean_sha256"]=sha256((work/(n+".olean")).read_bytes()).hexdigest()
        print(n,"PASS" if ok else "FAIL "+stdout[:800],flush=True)
    if len(receipt["modules"])%10==0:
        (receipt_dir/"receipt.json").write_text(json.dumps(receipt)+"\n")
(receipt_dir/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
with tarfile.open(receipt_dir/"exact-sources-and-objects.tar.gz","w:gz",compresslevel=4) as tar:
    for n in schedule:
        tar.add(work/(n+".lean"),arcname="sources/"+n+".lean")
        if receipt["modules"][n]["accepted"]:
            for f in work.glob(n+".olean*"):
                tar.add(f,arcname="objects/"+f.name)
if not all(v["accepted"] for v in receipt["modules"].values()): raise SystemExit(1)
