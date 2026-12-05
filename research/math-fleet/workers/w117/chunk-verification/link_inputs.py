"""Collect content-verified completed checks, rebuilding only missing pilot modules for the final link."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile

REPO="tharunekam/math-work"
PILOT=47495023467
REST=47496298366
CURRENT=Path.cwd()
PACKET=CURRENT/"research/math-fleet/workers/w117/chunk-verification"
W02=CURRENT/"research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4"
WORK=CURRENT/"link-evidence"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def api(route):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{REPO}/"+route]))
def download(artifact):
    dest=WORK/(str(artifact["id"])+".zip")
    with dest.open("wb") as out:
        subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"],stdout=out,check=True)
    if "sha256:"+sha(dest)!=artifact["digest"]:
        raise ValueError(f"GitHub artifact digest mismatch for {artifact['id']}")
    return dest
def recorded(archive):
    with zipfile.ZipFile(archive) as z:
        return {int(p.removeprefix("GreenChunk").removesuffix(".receipt.json")) for p in z.namelist()
            if p.startswith("GreenChunk") and p.endswith(".receipt.json") and json.loads(z.read(p))["verified"]}
def main():
    WORK.mkdir(exist_ok=True)
    durable=PACKET/"verified"
    prior=durable/"cuts015-022.zip"
    if sha(prior)!="011dfcecf558c81856ab6526f9b34b2564946cc9ff3454f40124ed869ea03598":
        raise ValueError("Changed prior signed artifact")
    selected=[]
    for attempt in range(60):
        next_ar=api(f"actions/runs/{REST}/artifacts")["artifacts"]
        selected=[x for x in next_ar if x["name"]=="green17-kernel-023-220" and not x["expired"]]
        if len(selected)==1:
            break
        run=api(f"actions/runs/{REST}")
        if run["status"]=="completed" and run["conclusion"]!="success":
            raise ValueError(f"Required disjoint run {REST} finished {run['conclusion']}")
        time.sleep(15)
    if len(selected)!=1:
        raise ValueError("The complete disjoint 023–220 artifact is required")
    rest=download(selected[0])
    if recorded(rest)!=set(range(23,221)):
        raise ValueError("Missing newly proved 023–220 case")
    zips=[prior,rest]
    pilot_arts=api(f"actions/runs/{PILOT}/artifacts")["artifacts"]
    for row in pilot_arts:
        if row["name"].startswith("green17-kernel-") and not row["expired"]:
            zips.append(download(row))
    present=set.union(*(recorded(z) for z in zips))
    needed=sorted(set(range(6,15))-present)
    local=WORK/"missing-pilot"
    local.mkdir(exist_ok=True)
    if 6 in needed:
        # Reuse W117's independently kernel-checked first object and its original provenance.
        bundle=durable/"cut006-objects.tar.xz"
        if sha(bundle)!="a44bd4152a00e5b09a5b60d7a56377d0b0bb6b40357b71c5000848f171f96609":
            raise ValueError("Changed first checked objects")
        with tarfile.open(bundle,"r:xz") as tar:
            for name in ["PureCut.olean","GreenStates.olean","GreenChunk006.olean"]:
                (local/name).write_bytes(tar.extractfile(name).read())
        for name in ["PureCut.receipt.json","GreenStates.lean","GreenStates.receipt.json","GreenChunk006.lean","GreenChunk006.log","GreenChunk006.receipt.json"]:
            shutil.copy(durable/name,local/name)
        shutil.copy(W02/"progress-0030/hitting-formal/modular/checked-through-005/PureCut.lean",local/"PureCut.lean")
        (local/"PureCut.log").write_text("")
        (local/"GreenStates.log").write_text("")
        needed.remove(6)
    if needed:
        subprocess.run([sys.executable,str(PACKET/"verify_chunks.py"),"--out",str(local),"--chunks",*map(str,needed)],check=True)
    if any(local.glob("*.receipt.json")):
        archive=WORK/"local-pilot.zip"
        with zipfile.ZipFile(archive,"w",zipfile.ZIP_DEFLATED) as z:
            for f in local.iterdir():
                if f.suffix in {".lean",".olean",".json",".log"}:
                    z.write(f,f.name)
        zips.append(archive)
    if set.union(*(recorded(z) for z in zips))!=set(range(6,221)):
        raise ValueError("All 215 new numerical statements required")
    target=W02/"progress-2354/hitting-formal/ChunkedEightAudit.lean"
    out=WORK/"objects"
    subprocess.run([sys.executable,str(PACKET/"assemble_all.py"),str(target),str(out),*map(str,zips)],check=True)
    text=target.read_text()
    tail=text[text.rindex("theorem eight_excluded "):]
    (out/"ExactOriginalEight.lean").write_text("import GreenEight\nimport OriginalBridge\n\nnamespace GreenHitting\n"+tail)
    (WORK/"provenance.json").write_text(json.dumps({"rest":selected,"pilot_available":pilot_arts,"pilot_reconstructed":needed,
        "archives":[{"name":z.name,"sha256":sha(z)} for z in zips]},indent=2)+"\n")
if __name__=="__main__":
    main()
