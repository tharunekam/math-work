"""Recover the two native artifacts, then compile both exact reduction imports."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import zipfile

root=Path(os.environ["GITHUB_WORKSPACE"])
here=Path(__file__).resolve().parent
manifest=json.loads((here/"native-inputs.json").read_bytes())
results=root/"results"
results.mkdir(exist_ok=True)
repo="repos/tharunekam/math-work"

def api(path):
    data=subprocess.check_output(["gh","api",repo+path])
    return json.loads(data)

def verify_artifact(entry):
    run=api("/actions/runs/"+str(entry["run_id"]))
    if (run["head_sha"] != entry["worker_commit"] or run["conclusion"] != "success"
            or run["head_branch"] != "research/math-fleet/w844" or run["run_attempt"] != entry["attempt"]
            or run["path"] != entry["workflow"]):
        raise ValueError("Native run provenance changed")
    artifact=api("/actions/artifacts/"+str(entry["artifact"]))
    if (artifact["workflow_run"]["id"] != run["id"] or artifact["expired"]
            or artifact["name"] != entry["name"] or artifact["digest"] != entry["zip_digest"]):
        raise ValueError("Native artifact provenance changed")
    archive=root/(entry["directory"]+".zip")
    with archive.open("wb") as stream:
        subprocess.run(["gh","api",repo+"/actions/artifacts/"+str(artifact["id"])+"/zip"],stdout=stream,check=True)
    if "sha256:"+hashlib.sha256(archive.read_bytes()).hexdigest() != artifact["digest"]:
        raise ValueError("Artifact transfer digest mismatch")
    output=root/entry["directory"]
    output.mkdir()
    with zipfile.ZipFile(archive) as files:
        for item in files.infolist():
            path=PurePosixPath(item.filename)
            if path.is_absolute() or ".." in path.parts or "\\" in item.filename:
                raise ValueError("Unexpected artifact entry")
        files.extractall(output)
    archive.unlink()

for source in manifest["artifacts"]:
    verify_artifact(source)

formal=root/"formal"
public=root/"public-fork"
canonical=root/"canonical"
library=formal/"OMAReductions"
library.mkdir(exist_ok=True)
config=formal/"lakefile.toml"
if 'name = "OMAReductions"' in config.read_text(encoding="utf8"): raise ValueError("Unexpected library before build")
with config.open("a",encoding="utf8") as out:
    out.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\nleanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
registry={}
for rel, source in manifest["reductions"].items():
    current=(canonical if source["repo"]=="canonical" else public)/rel
    raw=current.read_bytes()
    blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if blob != source["blob"]: raise ValueError("Unexpected registered reduction "+rel)
    module="R_"+Path(rel).stem.replace(".","_")
    shutil.copy2(current,library/(module+".lean"))
    registry[rel]={"blob":blob,"module":"OMAReductions."+module}
targets=[registry[path]["module"] for path in manifest["last_parents"]]
command=["lake","build",*targets]
with (results/"reduction-build.log").open("wb") as stream:
    proc=subprocess.run(command,cwd=formal,stdout=stream,stderr=subprocess.STDOUT)
(results/"staged.json").write_text(json.dumps({"files":registry,"command":command,"exit":proc.returncode,"artifacts":manifest["artifacts"]},indent=2)+"\n")
proc.check_returncode()
