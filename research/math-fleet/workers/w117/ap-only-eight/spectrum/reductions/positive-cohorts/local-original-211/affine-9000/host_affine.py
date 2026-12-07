"""Check the exact original-counterexample theorem against the authenticated W02 kernel object."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import zipfile

def digest(data):
    return hashlib.sha256(data).hexdigest()
def main():
    source=Path(sys.argv[1]).resolve()
    out=Path(sys.argv[2]).resolve()
    out.mkdir(parents=True,exist_ok=True)
    base=source/"research/math-fleet/workers/w117/ap-only-eight"
    root=base/"spectrum/reductions/positive-cohorts/local-original-211/affine-9000"
    authenticated=source/"research/math-fleet/workers/w117/chunk-verification/verified/linked-eight/original/eight.zip"
    assert digest(authenticated.read_bytes())=="c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755"
    with zipfile.ZipFile(authenticated) as z:
        (out/"KernelBridge.olean").write_bytes(z.read("formal/KernelBridge.olean"))
    module="AffineCompact"
    shutil.copyfile(root/(module+".lean"),out/(module+".lean"))
    src=(out/(module+".lean")).read_text()
    assert src.startswith("import KernelBridge") and "#print axioms W117AffineProjection.all_source_consequences" in src
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",src)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),os.environ.get("LEAN_PATH","")]))
    subprocess.run([sys.executable,str(base/"compile_module.py"),module],cwd=out,env=env,check=True)
    receipt=json.loads((out/(module+".json")).read_text())
    assert receipt["source_sha256"]==digest(src.encode()) and receipt["object_sha256"]==digest((out/(module+".olean")).read_bytes())
    assert receipt["exit"]==0 and receipt["run_id"]==os.environ["GITHUB_RUN_ID"] and receipt["source_head"]==os.environ["GITHUB_SHA"]
    assert "4.33.1" in receipt["lean"] and "W117AffineProjection.all_source_consequences" in receipt["stdout"]
    axs=re.findall(r"depends on axioms: \[([^\]]*)\]",receipt["stdout"])
    assert axs and all(set(x.strip() for x in a.split(","))<={"propext","Quot.sound","Classical.choice"} for a in axs)
    (out/"verified-31.json").write_text(json.dumps(dict(ordinary_lean=True,whole_H4_proved=False,
        original_sha256="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729",
        positive_lrat_sha256="63d0c7f895305cefbe144ce134841229498741bb8fd447f194feeaf6f04e8ce3",
        kernel_bridge_sha256=digest((out/"KernelBridge.olean").read_bytes()),consequences=31,
        bound_to="Green17Bridge.counterexampleCNF",scope="six geometry implications and 25 projected consequences",checker=receipt),indent=2)+"\n")
if __name__=="__main__":main()
