"""Compile the 68-site reduction and the first 16 original 90-site applications."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
CENSUS=ROOT/"census"
sys.path.insert(0,str(CENSUS))
from native_project import configure

def run(build,prior,exe):
    stock,version,restore=configure(build,prior,exe)
    locations=[HERE]+[ROOT/d for d in ("boundary","census","lean","forest","unit","extrema","affine","joins","halves")]
    checked=set()
    def compile_module(name):
        if name=="Std" or name in checked:
            return
        if name in stock.BASE:
            restore(name)
        else:
            src=next(d/(name+".lean") for d in locations if (d/(name+".lean")).is_file())
            target=build/(name+".lean")
            shutil.copyfile(src,target)
            for child in stock.imports(target):
                if child.startswith("MaskCapacity12") and (build/(child+".olean")).is_file():
                    continue
                compile_module(child)
            stock.kernel(build,name)
        checked.add(name)
    # The general implications and the explicit maximum witness run first.
    # Remaining finite applications use the existing proof-producing 12-site table.
    for module in ["FringeCover","Sharp68Split","ScoredMatrix"]:
        compile_module(module)
    subprocess.run([sys.executable,str(CENSUS/"check_mask_capacity.py"),str(build),str(prior),str(exe),"12"],check=True)
    for module in ["FirstEight21","FirstEight22"]:
        compile_module(module)
    names=[("Sharp68Split","Erdos142Interval90.Sharp68."+n) for n in ("last23","combine","attained")]
    names+=[("FringeCover","Erdos142Interval90.FringeCover."+n) for n in ("Tree.sound","exact_for")]
    names+=[("CommonSites","Erdos142Interval90.CrossingMatrix.strengthen_sound"),
            ("ScoredMatrix","Erdos142Interval90.CrossingMatrix.search_complete")]
    for k in (21,22):
        names+=[(f"FirstEight{k}",f"Erdos142Interval90.CrossingMatrix.FirstEight{k}."+n) for n in ("closed","original")]
    audit=stock.audit(build,"Sharp68AndMatrixAudit",names)
    receipt=dict(source=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,axioms=audit,
                 files={m:hashlib.sha256((build/(m+".lean")).read_bytes()).hexdigest() for m in sorted(checked)},
                 exit_status=0)
    (build/"core-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
