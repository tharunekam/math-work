"""Check the exact two-pin deletion formulas against the canonical upstream definitions."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ws = Path(os.environ["GITHUB_WORKSPACE"])
packet = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
sources = {
    "OMAStatements/S_erdos_132": ws / "upstream/statements/erdos-132.lean",
    "OMAReductions/R_erdos_132_R2": ws / "upstream/reductions/erdos-132.R2.lean",
    "CentralStars": ws / "evidence" / packet / "certificates/pinned-pencils/research/CentralStars.lean",
}
out = ws / "central-star-result"
out.mkdir(exist_ok=True)
build = Path(os.environ["RUNNER_TEMP"]) / "central-star-build"
build.mkdir(exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join([str(build), *(str(Path(s).resolve()) for s in
                                     env.get("LEAN_PATH","").split(os.pathsep) if s)])
version = subprocess.check_output(["lean","--version"], text=True).strip()
mathlib = subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],
                                  text=True).strip()
assert mathlib == "0df444a360eaa60ab8c11dca51a86af692955474" and "4.33.1" in version
receipt = dict(head=os.environ["GITHUB_SHA"], canonical="eaa7d9e2bb27066f8f2a5a5493a2b67039912812",
               formal="9097e2f90e66d2f6244209cb1c07f7120d17ec53", mathlib=mathlib, lean=version,
               modules={})
for name, path in sources.items():
    target=build/(name+".lean")
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(path,target)
    command=["lean","-j1","-o",name+".olean",name+".lean"]
    process=subprocess.run(command,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    text=process.stdout.decode(errors="replace")
    (out/(target.stem+".log")).write_text(text)
    used={dec:[x.strip() for x in xs.split(",") if x.strip()] for dec,xs in
          re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.M)}
    used.update((dec,[]) for dec in re.findall(r"^'([^']+)' does not depend on any axioms",text,re.M))
    source=target.read_text()
    wanted=re.findall(r"^#print axioms ([\w.]+)",source,re.M)
    clean=all(set(xs)<={"propext","Classical.choice","Quot.sound"} for xs in used.values())
    passed=process.returncode==0 and clean and "sorryAx" not in text and "uses 'sorry'" not in text
    if name=="CentralStars":
        passed=passed and len(wanted)==9 and set(wanted)==set(used)
    receipt["modules"][name]=dict(source_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
                                  command=command, exit=process.returncode, axioms=used, passed=passed)
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(name,process.returncode,text,flush=True)
    if not passed: raise SystemExit(1)
