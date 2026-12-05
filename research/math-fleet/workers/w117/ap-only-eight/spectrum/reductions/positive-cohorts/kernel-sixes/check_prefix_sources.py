"""Check and checkpoint the generated ordinary Lean modules for an original-CNF color exclusion."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile

packet, archived, output = map(lambda x: Path(x).resolve(), sys.argv[1:4])
name = sys.argv[4]
spec_file = packet/"kernel-input.json"
spec = json.loads(spec_file.read_bytes()) if spec_file.is_file() else None
assert name == spec["name"] if spec else name in ("EightRed", "SevenRed", "SixRed")
source = packet.parents[3]
generator = packet/"generate_strengthening.py"
reduction = source/"spectrum"/"reductions"/"lean"
sys.path.insert(0, str(reduction/"exact87"))
from github_checkpoint import publish

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

engine = output/"engine"
modules = output/"modules"
capsules = output/"checkpoints"
for path in (engine,modules,capsules):
    path.mkdir(exist_ok=True,parents=True)
with zipfile.ZipFile(archived/"eight.zip") as z:
    assert sha((archived/"eight.zip").read_bytes()) == "c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755"
    for member in ("KernelBridge.olean","OriginalBridge.olean"):
        (engine/member).write_bytes(z.read("formal/"+member))
    with tarfile.open(fileobj=io.BytesIO(z.read("evidence/link-evidence/linked-cut-objects.tar.xz")), mode="r:xz") as archive:
        (engine/"PureCut.olean").write_bytes(archive.extractfile("PureCut.olean").read())
with zipfile.ZipFile(archived/"signed.zip") as z:
    assert sha((archived/"signed.zip").read_bytes()) == "782a1589756b39f84fa651c63e19d1b29a3ac86974e59ffec22c59eae4ceab1d"
    (engine/"SignedOfCut.olean").write_bytes(z.read("SignedOfCut.olean"))
for m in ("SignedReplay","SignedOriginal"):
    shutil.copy(reduction/(m+".lean"),engine/(m+".lean"))
def checked(work, names):
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(work),str(engine),os.environ.get("LEAN_PATH","")]))
    subprocess.run([sys.executable,str(source/"compile_module.py"),*names],cwd=work,env=env,check=True)
checked(engine,["SignedReplay","SignedOriginal"])
subprocess.run([sys.executable,str(generator),str(packet),name,str(modules)],check=True)
manifest=(modules/"source-manifest.json").read_bytes()
data=json.loads(manifest)
if spec is None:
    expected=json.loads((packet/"strengthening-manifests.json").read_bytes())[name]
    assert sha(manifest)==expected["sha256"] and data["source_sha256"]==expected["ordinal_sha256"]
else:
    assert data["id"] == name and data["source_sha256"] == spec["ordinal_sha256"]
    assert data["guard"] == spec["guard"] and data["independently_checked_nodes"] == spec["nodes"]
    assert data["independently_checked_conflicts"] == spec["conflicts"]
ordered=data["modules"]
checkpoints=[]
prefix="research/math-fleet/workers/w117/ap-only-eight/"+packet.relative_to(source).as_posix()+"/kernel"
for first in range(0,len(ordered),24):
    batch=ordered[first:first+24]
    checked(modules,batch)
    bundle=capsules/(str(first//24)+".zip")
    with zipfile.ZipFile(bundle,"w",zipfile.ZIP_DEFLATED) as archive:
        for m in batch:
            r=json.loads((modules/(m+".json")).read_bytes())
            assert r["exit"]==0 and r["source_head"]==os.environ["GITHUB_SHA"] and str(r["run_id"])==os.environ["GITHUB_RUN_ID"]
            assert r["source_sha256"]==data["source_files"][m]==sha((modules/(m+".lean")).read_bytes())
            assert r["object_sha256"]==sha((modules/(m+".olean")).read_bytes()) and r["stdout"]==(modules/(m+".log")).read_text()
            assert not any(error in r["stdout"] for error in ("sorryAx","Lean.ofReduceBool","error:","warning:"))
            for ext in ("lean","olean","json","log"):
                archive.write(modules/(m+"."+ext),m+"."+ext)
    stamp={"name":name,"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"first":first,"modules":batch,
           "source_manifest_sha256":sha(manifest),"zip_sha256":sha(bundle.read_bytes())}
    head=publish(prefix,name+"/part"+str(first//24),{"index.json":(json.dumps(stamp,indent=2)+"\n").encode(),"kernel.zip":bundle.read_bytes()},
                 "W117: kernel-check "+str(len(batch))+" original "+name+" proof modules, batch "+str(first//24))
    checkpoints.append({"part":first//24,"commit":head,"modules":len(batch),"zip_sha256":stamp["zip_sha256"]})
    print(head,name,first,len(batch),flush=True)
top=ordered[-1]
final=json.loads((modules/(top+".json")).read_bytes())
assert "'W117ExactGuard"+name+".guard_excluded' depends on axioms:" in final["stdout"]
if spec:
    for theorem in spec["additional_axiom_reports"]:
        assert "'W117ExactGuard"+name+"."+theorem+"' depends on axioms:" in final["stdout"]
found=[t.strip() for group in re.findall(r"depends on axioms: \[([^\]]+)\]",final["stdout"]) for t in group.split(",")]
assert found and set(found)<={"propext","Quot.sound","Classical.choice"}
result={"scope":"This signed exclusion follows from the exact original counterexampleCNF under the recorded red and blue cells.",
        "name":name,"signed_dimacs":data["guard"],"numerical_steps":data["independently_checked_nodes"],
        "kernel_cuts":data["cuts"],"checked_modules":len(ordered),"checkpoints":checkpoints,"source_manifest_sha256":sha(manifest),
        "final_ordinary_receipt":final,"whole_H4_proved":False}
body=(json.dumps(result,indent=2)+"\n").encode()
(output/"result.json").write_bytes(body)
print(publish(prefix,name+"/complete",{"source-manifest.json":manifest,"result.json":body},
              "W117: verify the complete "+name+" exclusion on the canonical original Green17 formula"),flush=True)
