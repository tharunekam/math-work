"""Store the exact already-verified Actions ZIP archives on the worker's evidence branch."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

root = Path.cwd()
target=root/"evidence"/"research/math-fleet/workers/w9061635/verification/registered-consequences/native-archives"
target.mkdir(parents=True,exist_ok=True)
artifact_dir=root/"native-zips"
artifact_dir.mkdir(exist_ok=True)
rows=[
    ("canonical-conditional-windows.zip",16239971516,"b8d8e2db8d83d2677fb8b8a156735e6fe0e92c9d9ba068da730ac3434797a8b9",777185),
    ("last-199621-macos.zip",16240142817,"d1f27ffa2baf911bb1e46d165aac684463565fe49534754852ce296aeb5af3aa",497967),
    ("all-3407-numeric-macos.zip",16241150518,"5d5c53068693429a894a6a2c143dd4c7c5793c6f024fd7109ff7f48ef0b04263",1973434),
    ("unconditional-canonical-macos.zip",int(os.environ["FINAL_ID"]),os.environ["FINAL_DIGEST"],int(os.environ["FINAL_BYTES"]))
]
for filename,number,digest,size in rows:
    path=target/filename
    if not path.is_file():
        url=f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{number}/zip"
        subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","3",
                        "--header","Authorization: Bearer "+os.environ["GH_TOKEN"],
                        "--header","Accept: application/vnd.github+json","--output",str(path),url],check=True)
    assert path.stat().st_size==size and hashlib.sha256(path.read_bytes()).hexdigest()==digest,filename
    print(filename,number,size,digest,flush=True)
manifest=[{"file":filename,"github_artifact_id":number,"bytes":size,"sha256":h} for filename,number,h,size in rows]
(target/"archive-index.json").write_text(json.dumps(manifest,indent=2)+"\n")
