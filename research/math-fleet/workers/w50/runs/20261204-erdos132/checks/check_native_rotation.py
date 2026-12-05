"""Run the stock native Lean executable and keep the complete direct-module output."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
root = Path(os.environ["GITHUB_WORKSPACE"])
prefix = "research/math-fleet/workers/w50/runs/20261204-erdos132"
base = root / "evidence" / prefix
groups = [
    ("evidence", "incidence", ["RotationExceptions", "RotationRationalParameters", "RotationCoincidence",
        "GenericRotationSpectrum", "DistinctDisplacements", "RotationSpectrumMaximum", "RotationRadialPalettes",
        "RadialPaletteOverlap", "RadialRaySharpness", "RadialOccupancy"]),
    ("weight", "certificates/polygon", ["RegularFoldWeights"]),
    ("expressions", "finite", ["CyclotomicRadiusWitness", "PolygonPolynomial"]),
    ("evidence", "rings", ["RegularChordAngles", "RegularChordOrder", "RegularChordRealParts",
        "RegularChordCounts", "RegularChordFibers", "RegularCyclotomicCosine", "RegularChordWeights",
        "RegularChordPolynomial", "RegularChordExpression"])
]
sources = {n:root / checkout / prefix / folder / (n + ".lean")
           for checkout, folder, names in groups for n in names}
imports = {n: re.findall(r"^\s*import\s+([\w.]+)", file.read_text(encoding="utf-8"), re.M)
           for n, file in sources.items()}
if sys.argv[1]=="cache":
    modules = sorted({i for reqs in imports.values() for i in reqs if i.startswith("Mathlib.")})
    print("Pinned mathlib imports: "+str(modules), flush=True)
    subprocess.run(["lake.exe","exe","cache","get",*modules], check=True)
    version = subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"], text=True).strip()
    if version!="0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("wrong Mathlib "+version)
    sys.exit(0)
env=os.environ.copy()
env["LEAN_PATH"]=str(Path.cwd())+os.pathsep+env.get("LEAN_PATH","")
failed=set()
for name,file in sources.items():
    blocked=failed.intersection(imports[name])
    if blocked:
        failed.add(name)
        print("Blocked "+name+" on "+", ".join(sorted(blocked)),flush=True)
        continue
    dest=Path(name+".lean")
    shutil.copyfile(file,dest)
    print("::group::"+name,flush=True)
    print(hashlib.sha256(dest.read_bytes()).hexdigest()+"  "+dest.name,flush=True)
    args=["lean","-o",name+".olean",name+".lean"]
    print("+ "+" ".join(args),flush=True)
    p=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    output=p.stdout.decode("utf-8",errors="replace")
    print(output,end="" if output.endswith("\n") else "\n",flush=True)
    print("Lean exit "+str(p.returncode),flush=True)
    log=Path(name+".log")
    log.write_text(output,encoding="utf-8")
    audit=subprocess.run([sys.executable,str(base/"checks"/"audit_lean_log.py"),str(dest),str(log)],env=env)
    if p.returncode or audit.returncode:
        failed.add(name)
    print("::endgroup::",flush=True)
print("Native final errors or blocked dependencies: "+json.dumps(sorted(failed)),flush=True)
sys.exit(bool(failed))
