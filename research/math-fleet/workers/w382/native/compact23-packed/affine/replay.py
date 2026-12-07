"""Recheck every generated affine inequality and its signed-width bank in Lean 4.33.1."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

here=Path(__file__).resolve().parent
build,original,prior,executable=map(lambda p:Path(p).resolve(),sys.argv[1:5])
build.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(original/"census"))
from accepted_capacities import restore_capacities
from native_project import configure
stock,compiler,restore=configure(build,prior,executable)
archive=original/"native/compact23-packed/numeric-certificate-data.tar.gz"
finite=json.loads(subprocess.check_output(["node",str(here/"write-sources.mjs"),str(build),str(archive)],text=True))
assert finite["rows"]==2892 and finite["windows"]==89997 and finite["splits"]==446
origin=restore_capacities(build,compiler)
assert origin["worker"]=="7d141bd4fa3c7aec925b70ccbafdabbbe1900ac1"
shutil.copyfile(here/"DenseAffine.lean",build/"DenseAffine.lean")
manifest=json.loads((here/"manifest.json").read_bytes())
roots=[original/"halves",original/"census",original/"lean",original/"extrema",prior,prior/"adaptive"]
seen=set()
def stage(module):
    if module=="Std" or module in seen: return
    seen.add(module)
    file=build/(module+".lean")
    if module in stock.BASE:
        raw,clean=stock.pinned_input(module,prior)
        if file.exists(): assert file.read_bytes() in (raw,clean),module
        file.write_bytes(clean)
    elif not file.exists():
        paths=[r/file.name for r in roots if (r/file.name).is_file()]
        assert paths,module
        data=paths[0].read_bytes()
        assert all(p.read_bytes()==data for p in paths),module
        file.write_bytes(data)
    for child in stock.imports(file):stage(child)
stage("DenseAffine")
commands=[]
def limited(working,log,*arguments):
    cmd=[str(executable),"-DwarningAsError=true","-M4096",*arguments]
    commands.append(cmd)
    with log.open("w",encoding="utf-8") as stream:
        r=subprocess.run(cmd,cwd=working,env=os.environ|{"LEAN_PATH":str(working)},stdout=stream,stderr=subprocess.STDOUT,timeout=2400)
    out=log.read_text(encoding="utf-8")
    receipt={"command":cmd,"source_sha256":sha256((working/arguments[-1]).read_bytes()).hexdigest(),
             "stdout":out,"exit":r.returncode,"version":compiler}
    log.with_suffix(".execution.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print("W382_AFFINE_EXECUTION",json.dumps(receipt),flush=True)
    assert r.returncode==0 and not re.search(r"(?m)\b(?:warning|error):|\bsorryAx\b",out),log
    for entry in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",out):
        assert set(x.strip() for x in entry.split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}
stock.checked_process=limited
restore("DenseAffine")
mode=os.environ["W382_AFFINE_STAGE"]
rows=[f"DenseAffinePart{i:03}" for i in range(241)]
stageplan=[0,240] if mode=="pilot" else ([] if mode=="join" else [i for i in range(1,240) if (i-1)%12==int(mode)])
objects={}
for i in stageplan:
    module=rows[i]
    stock.kernel(build,module)
    assert f"'Erdos142Interval90.DenseAffine.checked{i:03}'" in (build/(module+".log")).read_text(encoding="utf-8")
    obj=build/(module+".olean");objects[obj.name]=sha256(obj.read_bytes()).hexdigest()
if mode=="join":
    completed=[]
    for shard in ["pilot",*(str(i) for i in range(12))]:
        files=list(Path("affine-verified").glob("**/affine-shard-"+shard+".json"))
        assert len(files)==1
        receipt=json.loads(files[0].read_bytes())
        assert receipt["commit"]==os.environ["GITHUB_SHA"] and receipt["exit"]==0 and receipt["compiler"]==compiler
        for name,digest in receipt["objects"].items():
            assert re.fullmatch(r"DenseAffinePart\d{3}\.olean",name)
            data=(files[0].parent/name).read_bytes()
            assert sha256(data).hexdigest()==digest
            (build/name).write_bytes(data);completed.append(name)
    assert sorted(completed)==sorted(n+".olean" for n in rows)
    stock.kernel(build,"DenseAffineComplete")
    audit=stock.audit(build,"AffineFinalAudit",[("DenseAffineComplete","Erdos142Interval90.DenseAffine."+n)
        for n in ("all_checked","catalogue_opposite")])
    assert len(audit)==2
report={"commit":os.environ["GITHUB_SHA"],"compiler":compiler,"stage":mode,"objects":objects,
        "command_count":len(commands),"parts":stageplan,"finite":finite,"exit":0}
(build/("affine-shard-"+mode+".json")).write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
print("W382_AFFINE_VERIFIED",json.dumps({k:v for k,v in report.items() if k!="objects"}),flush=True)
