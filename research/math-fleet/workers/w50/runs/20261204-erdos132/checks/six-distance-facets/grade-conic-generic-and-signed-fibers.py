"""Grade original seven-pin Cramer routing and quadratic sign certificates on stock Lean."""
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

packet, generated, work, output = [Path(p).resolve() for p in sys.argv[1:]]
work.mkdir(parents=True, exist_ok=True)
output.mkdir(parents=True, exist_ok=True)
stage_dirs = [generated, packet, packet.parents[1] / "finite"]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
ids = ["0001", "0104", "0349", "0583", "0693", "0750", "1672", "3702", "3746"]
targets = [kind + n for n in ids for kind in ("ConicGenericFour", "ConicGenericBank", "ConicSignedPinModels")]
stages = {}
def require(name):
    if name in stages or name == "Init" or name.startswith("Init."):
        return
    src = next((p / (name + ".lean") for p in stage_dirs if (p / (name + ".lean")).is_file()), None)
    if src is None:
        raise RuntimeError(f"missing direct dependency {name}")
    for line in src.read_text().splitlines():
        if line.startswith("import "):
            for dependency in line.split()[1:]:
                require(dependency)
    stages[name] = src
for target in targets:
    require(target)
env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
record = {"revision": subprocess.check_output(["git","-C",str(packet),"rev-parse","HEAD"],text=True).strip(),
          "lean": version, "targets": targets, "modules": {}}
for name, src in stages.items():
    source = src.read_bytes()
    if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", source.decode()):
        raise RuntimeError(f"disallowed proof token in {src}")
    (work / src.name).write_bytes(source)
    cmd = ["lean","-j1","-M","4800","-s","32768","-o",name+".olean",name+".lean"]
    result = subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = result.stdout.decode(errors="replace")
    (output/(name+".log")).write_bytes(result.stdout)
    requested = {s.split()[2] for s in source.decode().splitlines() if s.startswith("#print axioms ")}
    ax = {k:[a.strip() for a in v.split(",") if a.strip()] for k,v in
          re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log, re.M)}
    accepted = (result.returncode==0 and requested <= set(ax) and all(
        set(v)<={"propext","Classical.choice","Quot.sound"} for v in ax.values())
        and "sorryAx" not in log and "warning:" not in log)
    info = {"command":cmd, "source_sha256":sha256(source).hexdigest(), "stdout_sha256":sha256(result.stdout).hexdigest(),
            "exit":result.returncode,"axioms":ax,"accepted":accepted}
    if accepted:
        obj=work/(name+".olean")
        info["olean_sha256"]=sha256(obj.read_bytes()).hexdigest()
        shutil.copyfile(obj,output/obj.name)
    record["modules"][name]=info
    (output/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print(name,result.returncode,log,flush=True)
    if not accepted:
        raise SystemExit(1)
