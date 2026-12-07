"""Compile the registered Finset child against its original Boolean proof and pinned canonical statements."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

here=Path(__file__).resolve().parent
worker=here.parents[1]
child, build_arg, prior_arg, canonical_arg, executable_arg = sys.argv[1:]
if child not in {"H2","H3"}:
    raise ValueError(child)
build,prior,canonical,executable=map(lambda p: Path(p).resolve(),[build_arg,prior_arg,canonical_arg,executable_arg])
contract=json.loads((worker/"finset-package/four-capacities/contract.json").read_bytes())
output=Path(os.environ["W382_RECEIPTS"]).resolve()
output.mkdir(parents=True,exist_ok=True)
pin="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
version=subprocess.check_output([str(executable),"--version"],text=True).strip()
assert pin in version and "4.33.1" in version
official="Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2"
namespace="OMA.R_"+official.replace(".","_")
environment=os.environ.copy()
search=[str(Path(s).resolve()) for s in environment["LEAN_PATH"].split(os.pathsep) if s]
environment["LEAN_PATH"]=os.pathsep.join([str(build),*search])
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def blob(path):
    raw=path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def git(path,*args):
    return subprocess.check_output(["git","-C",path,*args],text=True).strip()

assert git(canonical,"rev-parse","HEAD")==contract["canonical"]
assert blob(prior/"CountTransfer.lean")=="2fdd2d3e8bded76cdfc78b65367f4ca7e68cbfb9"
for name,expected in contract["canonical_inputs"].items():
    assert blob(canonical/name)==expected,name
target_file=contract["files"]["four-capacities"]
assert blob(canonical/target_file["file"])==target_file["gitblob"]
assert digest(canonical/target_file["file"])==target_file["sha256"]
original="thinning-upper42.json" if child=="H2" else "dense23-upper-receipt.json"
original_receipt=json.loads((build/original).read_bytes())
assert original_receipt["exit_status"]==0
if child=="H2":
    assert original_receipt["physical_profiles"]==265779 and original_receipt["geometric_ranges"]==24
    assert "Erdos142Interval90.DenseHalves.Global42.exact_twenty_two" in original_receipt["axioms"]
else:
    assert original_receipt["theorem"]=="Erdos142Interval90.DensePopulation.P23.upperRecovered"
    assert original_receipt["source_sha256"]=="2578482c5234e4899275a647f53f845659eaa47dd3246b9393137cc7f074d047"
    assert len(original_receipt["axioms"])==259
modules={}
def compile_file(source, relative, audit=False):
    dest=build/relative
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source,dest)
    log=output/(relative.replace("/","_")+".log")
    obj=dest.with_suffix(".olean")
    cmd=[str(executable),"-DwarningAsError=true","-j1","-o",str(Path(relative).with_suffix(".olean")),relative]
    result=subprocess.run(cmd,cwd=build,env=environment,text=True,encoding="utf-8",
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=3600)
    log.write_text(result.stdout,encoding="utf-8")
    (output/(relative.replace("/","_")+".command.json")).write_text(json.dumps(cmd)+"\n")
    if result.returncode:
        raise RuntimeError(relative+": "+result.stdout[-5000:])
    if re.search(r"(?m)\b(?:error|warning):",result.stdout):
        raise RuntimeError(relative+": "+result.stdout[-5000:])
    modules[relative]=dict(command=cmd,exit_status=0,source_sha256=digest(dest),
                           object_sha256=digest(obj),stdout=result.stdout)
    if audit:
        shutil.copyfile(dest,output/dest.name)
        shutil.copyfile(obj,output/obj.name)

# Compile each actual imported reduction, in dependency order.
sources=[p for p in contract["canonical_inputs"] if p.startswith("reductions/")]+[target_file["file"]]
for name in sorted(sources,key=lambda p:len(Path(p).name)):
    label="R_"+Path(name).stem.replace(".","_")
    compile_file(canonical/name,"OMAReductions/"+label+".lean")
compile_file(worker/"extrema/CanonicalBridge.lean","IntervalBridge.lean")
compile_file(prior/"CountTransfer.lean","CountTransfer.lean")
compile_file(worker/"lean/Parity.lean","Parity.lean")
compile_file(worker/"lean/Orientation.lean","Orientation.lean")
original_text=(prior/"CountTransfer.lean").read_text()
from_index=original_text.index("private theorem window_count")
to_index=original_text.index("/-- A verified",from_index)
expected=original_text[from_index:to_index].replace("private theorem window_count","theorem registered_window_count")
assert expected in (here/"PublicCountWindow.lean").read_text()
for module in ["PublicCountWindow","RegisteredHalfTransfer","Registered"+child]:
    src=here/(module+".lean")
    if re.search(r"\b(?:sorry|admit|native_decide|sorryAx|implemented_by)\b|^\s*axiom\s",src.read_text(),re.M):
        raise ValueError(module)
    compile_file(src,src.name,True)

number=22 if child=="H2" else 23
conclusion="Erdos142Interval90.RegisteredHalves.case"+str(number)
audit_name="RegisteredChild"+child+"Audit.lean"
audit_source=output/audit_name
audit_source.write_text("import Registered"+child+"\nexample : "+namespace+"."+child+" := "+conclusion+
                       "\n#print axioms "+conclusion+"\n")
cmd=[str(executable),"-DwarningAsError=true","--json",audit_name]
shutil.copyfile(audit_source,build/audit_name)
run=subprocess.run(cmd,cwd=build,env=environment,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
(output/"axioms.jsonl").write_text(run.stdout)
assert run.returncode==0,run.stdout[-4000:]
messages=[json.loads(line) for line in run.stdout.splitlines() if line]
assert len(messages)==1 and messages[0]["severity"]=="information",messages
match=re.fullmatch(r"'"+re.escape(conclusion)+r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",messages[0]["data"].strip())
assert match,messages
axioms=sorted(x.strip() for x in (match[1] or "").split(",") if x.strip())
assert set(axioms)<={"Classical.choice","propext","Quot.sound"}
shutil.copyfile(build/original,output/original)
record={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"toolchain":version,
        "candidate_reduction_sha256":target_file["sha256"],"parent_revision":contract["canonical"],
        "target":namespace+"."+child,"declaration":conclusion,"proof_population":number,
        "original_dependency_receipt":original,"modules":modules,"audit_command":cmd,
        "axioms":axioms,"exit_status":0,
        "scope":"Exact registered Finset signature. The research build imports independently verified physical certificate modules."}
(output/"verified.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps({k:v for k,v in record.items() if k!="modules"}))
