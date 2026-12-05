"""Read the returned original Lean ZIP and the available original C00 checker ZIPs."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path.cwd()
TEMP = Path(os.environ["RUNNER_TEMP"])
WORKER = Path("research/math-fleet/workers/w113")
OUT = TEMP / "readback-output"
RAY = OUT / WORKER / "checks/original-ray-minimum/47545933837"
PHYSICAL = OUT / WORKER / "checks/physical-originals"
RUN = 47545933837
ART = 15951125555
HEAD = "cfd1d1090335bebf8d912cffa04c62f58c99aeb6"
SHA = "e52f251e1429d2fba3d698a09a5e4731a8e07b176de3af453b86524a12c6158a"
PHYS_HEAD = "c583fdfb56f1210d0b360c76c173c65d35955585"
API = "repos/tharunekam/math-work/actions/"
def gh(path):
    return subprocess.check_output(["gh","api",API+path])
def digest(data):
    return hashlib.sha256(data).hexdigest()
def record(path, value):
    path.write_text(json.dumps(value,indent=2)+"\n")

def archive(meta, dest):
    data = gh("artifacts/"+str(meta["id"])+"/zip")
    assert len(data)==meta["size_in_bytes"] and "sha256:"+digest(data)==meta["digest"]
    dest.write_bytes(data)

def read_ray():
    RAY.mkdir(parents=True)
    meta=json.loads(gh("artifacts/"+str(ART)))
    assert meta["workflow_run"]["id"]==RUN and meta["workflow_run"]["head_sha"]==HEAD
    assert meta["name"]=="w113-original-ray-minimum-"+HEAD and meta["digest"]=="sha256:"+SHA
    assert not meta["expired"] and meta["size_in_bytes"]==7214908
    p=RAY/(str(ART)+".zip")
    archive(meta,p)
    with zipfile.ZipFile(p) as z:
        assert z.testzip() is None
        members=z.namelist()
        assert len(members)==len(set(members))
        modules=json.loads(z.read("modules.json"))
        raw=(ROOT/WORKER/"notes/vega-uniform/original-minimum-source-bindings.json").read_bytes()
        assert digest(raw)=="9ba304d29d0b34f79116611cf8ee2e206f35eb7dae1eb9a97738dd1d5586295a"
        registry=json.loads(raw)
        expected={e["module"]:e for e in registry["modules"]}
        assert set(expected)==set(modules["accepted"])|set(modules["errors"])
        actual={}
        for name,receipt in modules["accepted"].items():
            assert receipt["exit"]==0 and receipt["source_sha256"]==expected[name]["sha256"]
            for suffix,key in [(".lean","source_sha256"),(".log","stdout_sha256"),(".olean","olean_sha256")]:
                assert digest(z.read(name+suffix))==receipt[key], name+suffix
            assert receipt==json.loads(z.read(name+".json"))
            actual[name]=receipt
        direct={}
        for name,err in modules["errors"].items():
            if "diagnostic" not in err:
                assert "failed_prerequisites" in err
                continue
            original=z.read(name+".log")
            failed=json.loads(z.read(name+"-failed.json"))
            assert failed["exit"]!=0 and failed["stdout_sha256"]==digest(original)
            assert failed["source_sha256"]==expected[name]["sha256"]==digest(z.read(name+".lean"))
            (RAY/(name+".log")).write_bytes(original)
            record(RAY/(name+"-failed.json"),failed)
            direct[name]=failed
            print(name+" original diagnostics",flush=True)
            print(original.decode(),flush=True)
        assert set(direct)=={"RayRationalDomain","C00BoundaryLower"}
        for fn in ["modules.json","complete-policy-inputs.json","runtime.json","explicit-original-half.json","physical-graph-inputs.json"]:
            if fn in members:(RAY/fn).write_bytes(z.read(fn))
        inventories={}
        for member in members:
            if member.endswith(".olean"):
                data=z.read(member)
                inventories[member]={"sha256":digest(data),"bytes":len(data)}
        record(RAY/"original-object-sha256.json",inventories)
        record(RAY/"original-readback.json",{"run":RUN,"head":HEAD,"artifact":ART,"archive_sha256":SHA,"original_files":len(members),"objects":len(inventories),"registered_native":actual,"originating":direct,"blocked":{k:v for k,v in modules["errors"].items() if "failed_prerequisites" in v}})
        print("Original object, registered-positive, originating and blocked counts:",len(inventories),len(actual),len(direct),len(modules["errors"])-len(direct),flush=True)

def read_physical():
    run=47509014649
    initial=json.loads(gh("runs/"+str(run)+"/artifacts?per_page=100"))["artifacts"]
    by_lane={}
    for row in initial:
        match=re.fullmatch(r"w113-early-c00-lane-(\d+)-"+PHYS_HEAD,row["name"])
        if not match or not (39<=int(match[1])<=48):continue
        assert not row["expired"] and row["workflow_run"]["id"]==run and row["workflow_run"]["head_sha"]==PHYS_HEAD
        lane=int(match[1])
        assert lane not in by_lane
        by_lane[lane]=row
    if not by_lane:return
    cache=TEMP/"original-zips"
    cache.mkdir(exist_ok=True)
    for art in by_lane.values():archive(art,cache/(str(art["id"])+".zip"))
    metadata=TEMP/"orig-meta.json"
    record(metadata,list(by_lane.values()))
    subprocess.run(["git","fetch","--depth=1","--filter=blob:none","origin","2a498abedd9dc4e25575c0cb13d101e6fc421782"],check=True)
    PHYSICAL.mkdir(parents=True,exist_ok=True)
    tool=ROOT/WORKER/"checks/original-readback/audit_original_batch.py"
    cmd=[sys.executable,"-S",str(tool),str(metadata),str(ROOT),str(TEMP/"bare-reader.git"),str(cache),str(PHYSICAL)]
    results=json.loads(subprocess.check_output(cmd))
    for row in results:
        assert row["id"]==by_lane[row["lane"]]["id"]
        print("Original C00 lane",row,flush=True)
    record(RAY/"physical-readback.json",results)

if __name__=="__main__":
    read_ray()
    read_physical()
