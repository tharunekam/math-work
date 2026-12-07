"""Stage only the original pure-Lean definitions used in the new sparse graph machinery."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

root=Path(os.environ["WORKER"]).resolve()
inputs=Path(__file__).with_name("sidecar-inputs.json")
work=Path("sidecar-stage").resolve()
out=Path("result/sidecar").resolve()
for row in json.loads(inputs.read_bytes()).values():
    target=work/row["path"]
    target.parent.mkdir(parents=True,exist_ok=True)
    raw=(root/row["path"]).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=row["sha256"]:
        raise ValueError("source changed: "+row["path"])
    target.write_bytes(raw)
checker=work/"local-balls/verify_modules.py"
checker.parent.mkdir(exist_ok=True)
raw=(root/"local-balls/verify_modules.py").read_bytes()
if hashlib.sha256(raw).hexdigest()!="88d3e71ec351cef420638aebb523fdd809e7e796f9ef06a3bc383c781bb7ee94":
    raise ValueError("strict verifier changed")
checker.write_bytes(raw)
shutil.copyfile(inputs,checker.with_name("kernel-inputs.json"))
out.mkdir(parents=True,exist_ok=True)
sys.exit(subprocess.call([sys.executable,"-I",str(checker),sys.argv[1],str(out)]))
