"""Check finite graph theorems and preserve diagnostics for independent branches."""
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
apex = packet / "factor-h2/apex"
mapping = {p.stem: p for folder in (spectral, apex) for p in folder.glob("*.lean")}
for name, relative in json.loads((packet/"factor-h2/turan/modules.json").read_bytes()).items():
    mapping.setdefault(name,evidence/relative)
for directory in (packet/"factor-h2/turan", packet/"factor-h2/orders"):
    for src in directory.glob("*.lean"):
        mapping.setdefault(src.stem, src)
modules = []
imports = set()
visiting = set()
dependencies = {}

def visit(name):
    if name in visiting:
        raise ValueError(f"Cyclic import at {name}")
    if name in modules:
        return
    visiting.add(name)
    src = mapping[name].read_text()
    dependencies[name] = []
    for imp in re.findall(r"^import ([\w.]+)$", src, re.M):
        if imp.startswith("Mathlib."):
            imports.add(imp.replace(".", "/")+".lean")
        elif imp == "Archive.Wiedijk100Theorems.FriendshipGraphs":
            archive = Path(*imp.split(".")).with_suffix(".lean")
            for dependency in re.findall(r"^(?:public )?import (Mathlib\.[\w.]+)$", archive.read_text(), re.M):
                imports.add(dependency.replace(".", "/")+".lean")
        elif imp.split(".")[0] not in {"Std","Lean","Init"}:
            dependencies[name].append(imp)
            visit(imp)
    visiting.remove(name)
    modules.append(name)

targets = {
    "LeaveEquitable": ["quotient_from_graph"],
    "InfinityOrders": ["projective_order", "consecutive_orders"],
    "ApexExtremal": ["maximum_degree", "exact_directed"],
    "EndpointUpperMathlib": ["exclude"],
    "EndpointFriendship": ["exclude", "maximum_degree", "exact_directed"],
    "MatchingOdd": ["excluded_mod_six"],
    "ProjectiveRegularGraphs": ["consecutive_orders", "obstruction_location"],
    "Graph59": ["impossible"],
}
for target in targets:
    visit(target)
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
failed = set()
for name in modules:
    if any(module in failed for module in dependencies[name]):
        failed.add(name)
        records.append({"module":name,"passed":False,"unavailable_dependencies":[m for m in dependencies[name] if m in failed]})
        continue
    src=mapping[name]
    local=build/src.name
    shutil.copyfile(src,local)
    proc=subprocess.run(["lean","-j1","-o",f"{name}.olean",src.name],env=env,cwd=build,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=proc.stdout.decode(errors="replace")
    (result/(name+".log")).write_text(log)
    ax={a.strip() for m in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",log) for a in m.split(",") if a.strip()}
    reports=re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",log)
    passed=proc.returncode==0 and not bool(ax-allow) and not re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:",log)
    if name in targets:
        passed=passed and all(f"Ramsey552.{name}.{theorem}" in reports for theorem in targets[name])
    if name=="LeaveComponents":
        passed=passed and all("Ramsey552.LeaveComponents."+i in reports for i in ("cycles","component_walk","chart","component_count_ne_two"))
    records.append({"module":name,"source":str(src.relative_to(evidence)),"sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"exit_code":proc.returncode,"axioms":sorted(ax),"declarations":reports,"passed":bool(passed)})
    (result/"modules.json").write_text(json.dumps(records,indent=2)+"\n")
    print(f"{name}: {'passed' if passed else 'failed'}",flush=True)
    if not passed:
        print(log,flush=True)
        failed.add(name)
(result/"modules.json").write_text(json.dumps(records,indent=2)+"\n")
sys.exit(int(bool(failed)))
