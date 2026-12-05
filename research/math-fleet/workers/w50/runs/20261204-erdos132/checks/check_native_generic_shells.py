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
entries=[
  "placement:incidence/IncidenceBudget",
  "placement:incidence/CircleIncidence",
  "placement:lines/CollinearRare",
  "placement:rings/SeparatedCircles",
  "placement:rings/TwoRingGeometry",
  "translation:rings/RegularRingCoordinates",
  "evidence:incidence/RotationRationalParameters",
  "evidence:incidence/DistinctDisplacements",
  "evidence:incidence/RotationExceptions",
  "evidence:incidence/RotationCoincidence",
  "evidence:incidence/GenericRotationSpectrum",
  "placement:incidence/TemplateRotation",
  "placement:incidence/TemplatePlacement",
  "placement:rings/TemplateCrossRarity",
  "translation:rings/TranslationParabola",
  "translation:rings/GenericTranslation",
  "translation:rings/TranslationParameterBudget",
  "evidence:incidence/PhysicalRotationSpectrum",
  "evidence:incidence/GenericRigidPlacement",
  "evidence:incidence/RotationRadialPalettes",
  "evidence:incidence/RadialPaletteOverlap",
  "placement:rings/PinInsertion",
  "placement:incidence/GenericTemplateRarity",
  "placement:incidence/RotationSignatureRarity",
  "evidence:incidence/RadialPaletteRarity",
  "evidence:incidence/RadialRaySharpness",
  "evidence:incidence/RadialOccupancy",
  "evidence:incidence/RadialOccupancyRarity",
  "evidence:incidence/RadialShellBudget",
  "evidence:incidence/RadialShellRarity"
]
if len(sys.argv) == 2:
    entries = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
sources={}
for spec in entries:
    checkout,relative=spec.split(":")
    sources[Path(relative).name]=root/checkout/prefix/(relative+".lean")
imports = {n: re.findall(r"^\s*import\s+([\w.]+)", file.read_text(encoding="utf-8"), re.M)
           for n, file in sources.items()}
env=os.environ.copy()
env["LEAN_PATH"]=str(Path.cwd())+os.pathsep+env.get("LEAN_PATH","")
raw=root/"upstream"/"statements"/"erdos-132.lean"
canonical=Path("OMAStatements/S_erdos_132.lean")
canonical.parent.mkdir(exist_ok=True)
shutil.copyfile(raw,canonical)
print("Raw canonical SHA256 "+hashlib.sha256(raw.read_bytes()).hexdigest(),flush=True)
subprocess.run(["lean","-o",str(canonical.with_suffix(".olean")),str(canonical)],env=env,check=True)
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
