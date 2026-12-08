"""Check the listed 40-point boards with the pinned ordinary Lean kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

source = Path(__file__).resolve().parent
receipt = Path("receipt").resolve()
build = Path("build").resolve()
receipt.mkdir(exist_ok=True)
build.mkdir(exist_ok=True)
modules = ["FortyWitnesses", "Boards23", "Boards22", "Boards21"]
compiler = subprocess.check_output(["lean", "--version"], text=True).strip()
if "4.33.1" not in compiler or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in compiler:
    raise ValueError(compiler)
manifest = json.loads((source/"inventory.json").read_text(encoding="utf-8"))
results = {}
for name in modules:
    target = build/(name+".lean")
    shutil.copyfile(source/target.name,target)
    contents = target.read_bytes()
    source_hash = sha256(contents).hexdigest()
    if source_hash != manifest["source_sha256"][target.name]:
        raise ValueError("Changed source "+name)
    if re.search(rb"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", contents):
        raise ValueError("Unpermitted declaration or proof placeholder in "+name)
    cmd = ["lean", "-DwarningAsError=true", "-M6144", "-o", name+".olean", target.name]
    launch = time.monotonic()
    with (receipt/(name+".log")).open("wb") as log:
        proc = subprocess.run(cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),
                              stdout=log,stderr=subprocess.STDOUT,timeout=1800)
    output = (receipt/(name+".log")).read_text(encoding="utf-8",errors="replace")
    print(name,output,flush=True)
    lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]",output)
    allowed = {"propext","Quot.sound","Classical.choice"}
    audits = len(lists)+output.count("does not depend on any axioms")
    clean = audits == contents.count(b"#print axioms ") and all(
        set(x.strip() for x in names.split(",") if x.strip()) <= allowed for names in lists)
    obj = build/(name+".olean")
    accepted = proc.returncode == 0 and obj.exists() and clean and "sorryAx" not in output
    results[name] = {"source_sha256":source_hash,"command":cmd,"exit_status":proc.returncode,
                     "seconds":round(time.monotonic()-launch,3),"axiom_reports":audits,"accepted":accepted,
                     "stdout":output,"object_sha256":sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    report = {"source_commit":os.environ["CANDIDATE"],"workflow_commit":os.environ["GITHUB_SHA"],
              "run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,"modules":results}
    (receipt/"original.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    if not accepted:
        raise RuntimeError("Kernel or axiom audit failed for "+name)
