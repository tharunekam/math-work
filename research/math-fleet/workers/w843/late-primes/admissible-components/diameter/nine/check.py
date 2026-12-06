"""Recover verified Windows objects and compile the exact extremal-diameter theorem."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import importlib.util
import json
import os
import re
import shutil
import subprocess
import time

root = Path(__file__).resolve().parent
component = root.parent.parent
witness = component / "witness-rows"
out = Path("sharp-results").resolve()
out.mkdir()
build = out/"sources"
build.mkdir()
objects = out/"objects"
objects.mkdir()
allowed = {"propext","Classical.choice","Quot.sound"}
receipts = {"worker":os.environ["GITHUB_SHA"],"restored":{},"modules":{},"complete":False}
def digest(data): return sha256(data).hexdigest()
def save(): (out/"kernel.json").write_text(json.dumps(receipts,indent=2)+"\n")
def gh(path):
    return subprocess.check_output(["gh","api","repos/tharunekam/math-work/"+path])
spec = json.loads((root/"inputs.json").read_bytes())
for packet in spec["archives"]:
    aid = str(packet["artifact"])
    remote = json.loads(gh("actions/artifacts/"+aid))
    assert remote["digest"]=="sha256:"+packet["sha256"]
    assert (remote["workflow_run"]["id"],remote["workflow_run"]["head_sha"])==(packet["run"],packet["commit"])
    binary = gh("actions/artifacts/"+aid+"/zip")
    assert len(binary)==packet["bytes"] and digest(binary)==packet["sha256"]
    with ZipFile(BytesIO(binary)) as z:
        if z.testzip() is not None: raise ValueError("CRC failure")
        original = json.loads(z.read("kernel.json"))
        assert original["worker_commit"]==packet["commit"] and original["gap"]==9
        if "prerequisite" in original:
            assert original["prerequisite"]["artifact"]==spec["archives"][0]["artifact"]
            assert "timed out" in original["error"]
        for name,record in original["modules"].items():
            if record.get("exit")!=0: continue
            src = z.read("sources/"+name+".lean")
            assert record.get("stderr","")=="" and digest(src)==record["source_sha256"]
            assert "sorryAx" not in record.get("stdout","") and "warning:" not in record.get("stdout","")
            assert all(set(xs)<=allowed for xs in record["axioms"].values())
            objs = record.get("objects",{})
            assert name+".olean" in objs
            for file,expected in objs.items():
                assert Path(file).name==file and file.startswith(name+".olean")
                data = z.read("objects/"+file)
                assert digest(data)==expected
                dest=build/file
                if dest.exists() and dest.read_bytes()!=data: raise ValueError("inconsistent object "+file)
                dest.write_bytes(data)
            receipts["restored"][name] = {"artifact":int(aid),"source_sha256":digest(src),"objects":objs,"axioms":record["axioms"]}
        if packet==spec["archives"][0]:
            compiler=original["compiler_sha256"]
            version=original["lean_version"]
assert {"Component","Case9Data","Case9Normalized"}<=set(receipts["restored"])
assert {"Fleet687.Component.Case9.upper_in_normalized_period"}==set(receipts["restored"]["Case9Normalized"]["axioms"])
loader_path=Path("native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py").resolve()
loader_spec=importlib.util.spec_from_file_location("native_loader",loader_path)
loader=importlib.util.module_from_spec(loader_spec);loader_spec.loader.exec_module(loader)
loader.TEMP=Path(os.environ["RUNNER_TEMP"])/"w843-sharp-nine-toolchain"
loader.TEMP.mkdir()
lean=loader.toolchain()
actual_version=subprocess.check_output([str(lean),"--version"],text=True,encoding="utf-8").strip()
assert actual_version==version and digest(lean.read_bytes())==compiler
receipts.update(lean_version=version,compiler_sha256=compiler)
print("Restored",len(receipts["restored"]),"fully checked source/object records",flush=True)
save()
subprocess.run(["node",str(witness/"build.mjs"),str(component/"sliced/generated/case9/Case9.lean"),"9",str(witness/"manifest.json"),str(build)],check=True)
plan=json.loads((witness/"manifest.json").read_bytes())
for name,src in [("Case9Upper",root/"Case9Upper.lean"),("WitnessRows",witness/"WitnessRows.lean"),("Case9Sharp",root/"Case9Sharp.lean")]:
    shutil.copyfile(src,build/(name+".lean"))
core = receipts["restored"]["Component"]["source_sha256"]
assert core==plan["core"]
decs={"Case9Upper":["Fleet687.Component.Case9.upper"],
      "WitnessRows":["Fleet687.Component.WitnessRows."+s for s in ["missingIndex","missingOfDivisor","avoidsOddOfRows"]]}
decs.update({k:v["reports"] for k,v in plan["cases"]["9"]["modules"].items()})
decs["Case9Sharp"]=["Fleet687.Component.Case9.sharpDiameter"]
hashes={"Case9Upper":spec["upper_sha256"],"WitnessRows":plan["logic"],"Case9Sharp":spec["sharp_sha256"]}
hashes.update({n:v["sha256"] for n,v in plan["cases"]["9"]["modules"].items()})
for name,decls in decs.items():
    raw=(build/(name+".lean")).read_bytes()
    assert digest(raw)==hashes[name]
    cmd=[str(lean),"-DwarningAsError=true","-o",name+".olean",name+".lean"]
    row={"source_sha256":digest(raw),"command":cmd}
    receipts["modules"][name]=row
    begin=time.monotonic()
    try:
        proc=subprocess.run(cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),capture_output=True,timeout=1800)
    except subprocess.TimeoutExpired:
        row.update(seconds=round(time.monotonic()-begin,3),error="time limit");save();raise
    log=proc.stdout+proc.stderr; text=log.decode()
    (out/(name+".log")).write_bytes(log)
    ax={d:loader.axioms(text,d) for d in decls} if proc.returncode==0 else {}
    row.update(seconds=round(time.monotonic()-begin,3),exit=proc.returncode,axioms=ax,stdout_sha256=digest(log))
    valid=proc.returncode==0 and not proc.stderr and all(set(vals)<=allowed for vals in ax.values()) and "sorryAx" not in text and "warning:" not in text
    row["accepted"]=valid
    row["objects"]={}
    for artifact in build.glob(name+".olean*"):
        row["objects"][artifact.name]=digest(artifact.read_bytes())
        shutil.copyfile(artifact,objects/artifact.name)
    save()
    print(name,row["seconds"],valid,text,flush=True)
    if not valid or name+".olean" not in row["objects"]: raise RuntimeError(name)
receipts["complete"]=True
save()
