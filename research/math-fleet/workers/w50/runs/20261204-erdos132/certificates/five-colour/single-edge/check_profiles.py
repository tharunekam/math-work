"""Compile the frequency implications and identify their inputs with the checked catalogue."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

sources = Path(__file__).resolve().parent
work = Path("single-edge-grade").resolve()
work.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(work)+os.pathsep+os.environ.get("LEAN_PATH",""))
lean = shutil.which("lean")
version = subprocess.check_output([lean,"--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
print(version,flush=True)
for name in ["CoverageCatalogue", "SingleEdgeProfiles", "SingleEdgeCatalogue"]:
    src = sources/(name+".lean") if name!="CoverageCatalogue" else sources.parents[1]/(name+".lean")
    shutil.copyfile(src,work/src.name)
    raw = src.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",raw)
    cmd = [lean, "-j1", "-o", name+".olean", src.name]
    result = subprocess.run(cmd,cwd=work,check=False,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,text=True,encoding="utf-8")
    print(name, result.stdout, flush=True)
    (work/(name+".log")).write_text(result.stdout,encoding="utf-8")
    result.check_returncode()
    for line in result.stdout.splitlines():
        if "depends on axioms:" in line:
            axioms = line.split("depends on axioms:",1)[1].strip().strip("[]")
            assert set(x.strip() for x in axioms.split(",")) <= {"propext","Quot.sound","Classical.choice"}
    for decl in re.findall(r"^#print axioms (\S+)",raw,re.M):
        assert "'"+decl+"' depends on axioms:" in result.stdout or "'"+decl+"' does not depend on any axioms" in result.stdout
    receipt = {"source_sha256":sha256(src.read_bytes()).hexdigest(),"lean":version,"command":cmd,"exit":0,"stdout":result.stdout,"object_sha256":sha256((work/(name+".olean")).read_bytes()).hexdigest()}
    (work/(name+".checked.json")).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
