import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
build=Path(sys.argv[1]).resolve()
lean=shutil.which("lean")
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
env=dict(os.environ,LEAN_PATH=str(build)+os.pathsep+os.environ.get("LEAN_PATH",""))
order=["CoverageCore","CoverageRows","CoverageRooted","CoverageCatalogue","ReducedExcluded","AmalgamationBatch",
       "FiveColourRejection","RedMask","NineSpokeWeight",*json.loads((build/"mask-order.json").read_text())]
report={"version":version,"charts":1397,"marked_roots":100,"modules":[]}
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for n in order:
    src=build/(n+".lean"); source=src.read_text(encoding="utf-8")
    assert not re.search(r"\b(sorry|axiom|unsafe|admit|native_decide)\b",source)
    obj=build/(n+".olean")
    command=[lean,"-j1","-o",obj.name,src.name]; print("+"," ".join(command),flush=True)
    process=subprocess.run(command,cwd=build,env=env,text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(process.stdout,flush=True)
    (build/(n+".log")).write_text(process.stdout,encoding="utf-8")
    row={"module":n,"command":command,"source_sha256":sha(src),"exit":process.returncode,"stdout":process.stdout}
    if process.returncode==0:row["object_sha256"]=sha(obj)
    report["modules"].append(row)
    (build/"red-masks-kernel.json").write_text(json.dumps(report,indent=2)+"\n")
    process.check_returncode()
    for target in re.findall(r"^#print axioms (\S+)",source,re.M):
        assert re.search("'"+re.escape(target)+r"' (depends on axioms:|does not depend on any axioms)",process.stdout)
    for axioms in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",process.stdout):
        assert set(axioms.split(", "))<={"propext","Quot.sound","Classical.choice"}
