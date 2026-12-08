"""Reuse a finished canonical Lake module without writing to its producer."""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("producer", type=Path)
parser.add_argument("consumer", type=Path)
parser.add_argument("canonical", type=Path)
parser.add_argument("records", type=Path)
parser.add_argument("--probe", action="store_true")
args = parser.parse_args()
producer, consumer, canonical, records = (p.resolve() for p in (args.producer,args.consumer,args.canonical,args.records))
records.mkdir(parents=True, exist_ok=True)
module = "R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1"
registered = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean"
source_blob = "dd8a4a6af2d243cac340f70e7afbbe40cb9192bb"
base = "bd86bdee34a2c77d42485717c46a7efcc55367c3"
formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
tc = Path("/home/agent/.codex/.arcade-git/aggregate-skills/swarm-lean-4.33.1.Q2rKxH/lean-4.33.1-linux/bin")
prefix = Path(".lake/build")
lib = Path("lib/lean/OMAReductions")
ir = Path("ir/OMAReductions")

def git(path,*cmd):
    return subprocess.check_output(["git","-C",path,*cmd],text=True).strip()

def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

def record(file,obj):
    (records/file).write_text(json.dumps(obj,indent=2)+"\n")

def utc():
    return datetime.now(timezone.utc).isoformat()

assert git(canonical,"rev-parse",base+":"+registered)==source_blob
assert git(canonical,"rev-parse","HEAD:"+registered)==source_blob
binding={"formal":formal,"canonical_base":base,"registered_source":registered,"source_blob":source_blob,"packages":{},"prior_outputs":{}}
for checkout in (producer,consumer):
    assert git(checkout,"rev-parse","HEAD")==formal
    assert (checkout/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.1"
    assert git(checkout,"hash-object",str(checkout/"OMAReductions"/(module+".lean")))==source_blob
consumer_packages={x.name for x in (consumer/".lake/packages").iterdir() if x.is_dir()}
producer_packages={x.name for x in (producer/".lake/packages").iterdir() if x.is_dir()}
assert consumer_packages==producer_packages
for name in sorted(consumer_packages):
    left=git(producer/".lake/packages"/name,"rev-parse","HEAD")
    right=git(consumer/".lake/packages"/name,"rev-parse","HEAD")
    assert left==right
    binding["packages"][name]=left
assert binding["packages"]["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474"
for earlier in ("R_Erdos1052_erdos_1052_R1","R_Erdos1052_erdos_1052_R1_H2_R1"):
    for ext in ("olean","trace"):
        rel=prefix/lib/(earlier+"."+ext);hashed=digest(consumer/rel)
        assert digest(producer/rel)==hashed
        binding["prior_outputs"][str(rel)]=hashed
binding["producer"]=str(producer);binding["consumer"]=str(consumer)
binding["timestamp"]=utc();record("source-binding.json",binding)
if args.probe:
    print("matched both registered predecessors and all dependency revisions",flush=True)
    raise SystemExit(0)

trace_rel=lib/(module+".trace"); tracepath=producer/prefix/trace_rel
exited=producer.parent/"results/lake-synchronous-prewarm.exit"
while not tracepath.exists():
    if exited.exists():
        rc=exited.read_text().strip()
        record("producer-exit-without-trace.json",{"observed":utc(),"exit":rc,"module":module})
        raise SystemExit(75)
    time.sleep(45)
trace=json.loads(tracepath.read_bytes());assert trace["synthetic"] is False
for label, ext, folder in [(trace["outputs"]["o"][0],"olean",lib),(trace["outputs"]["i"],"ilean",lib),(trace["outputs"]["c"],"c",ir)]:
    produced=producer/prefix/folder/(module+"."+ext)
    assert produced.stat().st_size>0
    assert produced.with_suffix("."+ext+".hash").read_text().strip()==label.split(".")[0]
files=[]
for folder in (lib,ir):
    for artifact in sorted((producer/prefix/folder).glob(module+".*")):
        if artifact.is_file() and artifact.suffix!=".trace" and not artifact.name.endswith(".setup.json"):
            files.append(folder/artifact.name)
files.append(trace_rel)
transferred={}
for rel in files:
    src=producer/prefix/rel; dest=consumer/prefix/rel; hashed=digest(src)
    if not dest.exists():
        temp=dest.with_name(dest.name+".shared.tmp")
        assert not temp.exists()
        shutil.copy2(src,temp)
        assert digest(temp)==hashed
        os.replace(temp,dest)
    assert digest(dest)==hashed
    transferred[str(rel)]=hashed
env=dict(os.environ,PATH=str(tc)+":"+os.environ["PATH"],LEAN_NUM_THREADS="1")
cmd=[str(tc/"lake"),"build","--no-build","OMAReductions."+module]
t=time.monotonic();run=subprocess.run(cmd,cwd=consumer,env=env,capture_output=True,text=True)
result={"time":utc(),"source_binding":binding,"trace_outputs":trace["outputs"],"transferred":transferred,"argv":cmd,"exit":run.returncode,"stdout":run.stdout,"stderr":run.stderr,"seconds":round(time.monotonic()-t,3)}
record("validated-third.json",result)
assert run.returncode==0,"Lake did not accept the transferred canonical trace"
print("authenticated the shared third ancestor and validated the genuine Lake trace",flush=True)
