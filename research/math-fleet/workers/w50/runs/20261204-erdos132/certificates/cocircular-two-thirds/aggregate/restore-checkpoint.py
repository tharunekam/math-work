"""Restore audited module receipts from an earlier attempt of the same held workflow."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

ws=Path(os.environ["GITHUB_WORKSPACE"])
target=ws/"circle-checkpoint"
repo=os.environ["GITHUB_REPOSITORY"]
name="w50-two-thirds-complete.yml"
branch=os.environ["GITHUB_REF_NAME"]
current=int(os.environ["GITHUB_RUN_ID"])
requested=os.environ.get("RESUME_RUN","").strip()
def api(path):
    return json.loads(subprocess.check_output(["gh","api","repos/"+repo+"/"+path]))
query="actions/workflows/"+name+"/runs?branch="+branch+"&per_page=12"
runs=api(query)["workflow_runs"]
if requested:
    if not requested.isdigit(): raise ValueError("invalid resume run")
    runs=[api("actions/runs/"+requested)]
for run in runs:
    if run["head_branch"]!=branch or not run["path"].split("@")[0].endswith("/"+name):continue
    if run["id"]!=current and run["status"]!="completed":continue
    art=api("actions/runs/"+str(run["id"])+"/artifacts?per_page=100")["artifacts"]
    good=[a for a in art if not a["expired"] and re.fullmatch(r"circle-complete-checkpoint-(?:foundations|small|rows-a|rows-b|finite|full)-\d+",a["name"])]
    good.sort(key=lambda a:a["id"],reverse=True)
    if not good:continue
    a=good[0]
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)/"source.zip"
        with dest.open("wb") as out:
            subprocess.run(["gh","api",f"repos/{repo}/actions/artifacts/{a['id']}/zip"],stdout=out,check=True)
        with dest.open("rb") as fh: digest=hashlib.file_digest(fh,"sha256").hexdigest()
        if a["digest"]!="sha256:"+digest or a["size_in_bytes"]!=dest.stat().st_size:
            raise ValueError("checkpoint SHA256 mismatch")
        with zipfile.ZipFile(dest) as z:
            for item in z.infolist():
                if item.is_dir(): continue
                rel=PurePosixPath(item.filename)
                if item.filename=="origin.json": continue
                valid=(not rel.is_absolute() and ".." not in rel.parts and len(rel.parts)>=2 and
                       rel.parts[0] in {"records","objects"} and
                       re.fullmatch(r"[A-Za-z0-9_./-]+",item.filename))
                if not valid:raise ValueError(f"unexpected checkpoint entry {rel}")
                out=target.joinpath(*rel.parts);out.parent.mkdir(parents=True,exist_ok=True)
                with z.open(item) as src,out.open("wb") as dst:shutil.copyfileobj(src,dst)
    target.mkdir(exist_ok=True)
    (target/"origin.json").write_text(json.dumps({"run":run["id"],"head":run["head_sha"],"artifact":a["id"],"digest":a["digest"]},indent=2))
    print("Restored prior candidate objects; each is checked again against its source and transitive dependency fingerprint.",run["id"],a["name"])
    break
else:
    print("Fresh aggregate: no prior eligible native checkpoint.")
