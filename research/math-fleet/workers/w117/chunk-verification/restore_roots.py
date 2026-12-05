"""Check archived proof bytes and materialize the previously checked root without rebuilding it."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import zipfile

packet, output, imports = map(Path, sys.argv[1:])
output.mkdir(parents=True, exist_ok=True)
imports.mkdir(parents=True, exist_ok=True)
records = json.loads((packet/"verified/hosted-conclusions.json").read_text())["public_github_workflow_verdicts"]
for name, row in records.items():
    a = row["artifact"]
    target = output/(name+".zip")
    with target.open("wb") as z:
        subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{a['id']}/zip"],stdout=z,check=True)
    if hashlib.sha256(target.read_bytes()).hexdigest() != a["sha256"]:
        raise ValueError("Authenticated archive digest mismatch: "+name)
    print(name, a["id"], a["sha256"], target.stat().st_size, flush=True)
terminal = output/"terminal"
with (output/"exact-eight-checked.json").open("w") as receipt:
    subprocess.run([sys.executable,str(packet/"validate_terminal.py"),str(output/"eight.zip"),
        records["eight"]["artifact"]["sha256"],str(terminal)],stdout=receipt, check=True)
with zipfile.ZipFile(output/"eight.zip") as z:
    members=[info for info in z.infolist() if Path(info.filename).name=="linked-cut-objects.tar.xz"]
    if len(members)!=1: raise ValueError("Ambiguous compiled cut bundle")
    with z.open(members[0]) as bundle, tarfile.open(fileobj=bundle,mode="r|xz") as tar:
        count=0
        for member in tar:
            p=Path(member.name)
            if not member.isfile() or str(p) != p.name or p.suffix != ".olean":
                raise ValueError("Unexpected cut archive member")
            with (imports/p.name).open("wb") as o:
                shutil.copyfileobj(tar.extractfile(member),o)
            count+=1
        if count!=218:
            raise ValueError(f"Expected 215 new cut objects plus two shared and one closure root, found {count}")
for name in ["KernelBridge","OriginalBridge","ExactOriginalEight"]:
    shutil.copy(terminal/(name+".olean"),imports)
if hashlib.sha256((imports/"GreenEight.olean").read_bytes()).hexdigest()!=hashlib.sha256((terminal/"GreenEight.olean").read_bytes()).hexdigest():
    raise ValueError("Duplicated GreenEight terminal differs inside the archive")
shutil.copy(packet/"verified/hosted-conclusions.json", output)
