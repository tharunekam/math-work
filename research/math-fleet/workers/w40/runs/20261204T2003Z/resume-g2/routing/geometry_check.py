"""Check the routing-to-geometry bridge against the same compiled closed case."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("lean",type=Path)
parser.add_argument("case",type=Path)
parser.add_argument("geometry",type=Path)
parser.add_argument("module",choices=("GeometryAdapter","Geometry39","Outcome39"))
args=parser.parse_args()
folder=args.case.resolve()
geometry=args.geometry.resolve()
module=args.module
source=folder/(module+".lean")
shutil.copyfile(Path(__file__).with_name(source.name),source)
env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(folder),str(geometry)]))
command=[str(args.lean.resolve()),"-j1","-DElab.async=false","-s","131072","-o",module+".olean",module+".lean"]
when=time.monotonic()
checked=subprocess.run(command,cwd=folder,env=env,capture_output=True,text=True)
digest=lambda x: sha256(x.read_bytes()).hexdigest()
kernel_ok=not checked.returncode and "warning:" not in checked.stdout and "sorryAx" not in checked.stdout
receipt=dict(module=module,command=command,working_directory=str(folder),lean_path=env["LEAN_PATH"],
    version=subprocess.check_output([str(args.lean),"--version"],text=True).strip(),
    source_sha256=digest(source),source_bytes=source.stat().st_size,
    dependencies={s:digest((folder if (folder/(s+".olean")).exists() else geometry)/(s+".olean"))
        for s in (x.split()[1] for x in source.read_text().splitlines() if x.startswith("import "))},
    elapsed_seconds=round(time.monotonic()-when,3),exit_code=checked.returncode,stdout=checked.stdout,stderr=checked.stderr,
    clean=kernel_ok,olean_sha256=digest(folder/(module+".olean")) if kernel_ok else None)
(folder/(module+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
print(checked.stdout,end="");print(checked.stderr,end="")
raise SystemExit(0 if kernel_ok else 1)
