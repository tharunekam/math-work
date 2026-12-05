"""Check the perfect-matching leave spectrum from its complete source dependencies."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

packet = Path(os.environ["PACKET_ROOT"]).resolve()
spectral = packet / "factor-h2/excess-spectral"
evidence = packet.parents[3]
mapping = {p.stem:p for p in spectral.glob("*.lean")}
for name, relative in json.loads((packet/"factor-h2/turan/modules.json").read_bytes()).items():
    mapping.setdefault(name,evidence/relative)
modules = []
imports = set()
visiting = set()

def visit(name):
    if name in visiting:
        raise ValueError(f"Cyclic import at {name}")
    if name in modules:
        return
    visiting.add(name)
    src = mapping[name].read_text()
    for imp in re.findall(r"^import ([\w.]+)$", src, re.M):
        if imp.startswith("Mathlib."):
            imports.add(imp.replace(".", "/")+".lean")
        elif imp.split(".")[0] not in {"Std","Lean","Init"}:
            visit(imp)
    visiting.remove(name)
    modules.append(name)

visit("MatchingSpectral")
if sys.argv[1:]==["--imports"]:
    print("\n".join(sorted(imports)))
    sys.exit(0)
result=Path(os.environ["RESULT"]).resolve()
build=Path(os.environ["BUILD"]).resolve()
build.mkdir(parents=True,exist_ok=True)
result.mkdir(parents=True,exist_ok=True)
env={**os.environ,"LEAN_PATH":str(build)+os.pathsep+os.environ.get("LEAN_PATH","")}
records=[]
allow={"propext","Classical.choice","Quot.sound"}
for name in modules:
    src=mapping[name]
    local=build/src.name
    shutil.copyfile(src,local)
    proc=subprocess.run(["lean","-j1","-o",f"{name}.olean",src.name],env=env,cwd=build,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=proc.stdout.decode(errors="replace")
    (result/(name+".log")).write_text(log)
    ax={a.strip() for m in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",log) for a in m.split(",") if a.strip()}
    reports=re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",log)
    passed=proc.returncode==0 and not bool(ax-allow) and not re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:",log)
    if name=="MatchingSpectral":
        passed=passed and all("Ramsey552.MatchingSpectral."+i in reports for i in ("cubic_trace","excluded","except_six"))
    records.append({"module":name,"source":str(src.relative_to(evidence)),"sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"exit_code":proc.returncode,"axioms":sorted(ax),"declarations":reports,"passed":bool(passed)})
    (result/"modules.json").write_text(json.dumps(records,indent=2)+"\n")
    print(f"{name}: {'passed' if passed else 'failed'}",flush=True)
    if not passed:
        print(log)
        sys.exit(1)

audit="import MatchingSpectral\n"+"\n".join("#print axioms Ramsey552."+n for n in (
    "MatchingCubic.cubic","MatchingSpectral.cubic_trace","MatchingSpectral.excluded",
    "MatchingSpectral.except_six"))+"\n"
check=subprocess.run(["lean","-j1","--stdin"],input=audit,cwd=build,env=env,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
(result/"final-reimport.log").write_text(check.stdout)
if check.returncode or "sorryAx" in check.stdout or check.stdout.count("depends on axioms:")!=4:
    print(check.stdout)
    sys.exit(1)
