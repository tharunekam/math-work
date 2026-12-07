"""Check all 409 weighted four-site obstructions against the stock 4.33.1 kernel."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

here=Path(__file__).resolve().parent.parent
sources=here/"certificates"/"nine-stars"
stage=Path.cwd()/"nine-star-stage"
stage.mkdir(exist_ok=True)
results=Path.cwd()/"results"
results.mkdir(exist_ok=True)
env=os.environ.copy()
env["LEAN_PATH"]=str(stage)
lean=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in lean:
    raise ValueError(lean)
report={"lean":lean,"source_commit":env.get("GITHUB_SHA","local"),"modules":{}}
groups={"stars":["NineStarBudget","NineStarThreshold","NineStarSlots","NineThresholdPage00","NineThresholdPage01","NineThresholdPage02","NineThresholdPage03","NineThresholdPage04","NineThresholdPage05","NineThresholdPage06","NineThresholdPage07","NineThresholdPage08","NineThresholdPage09","NineThresholdPage10","NineThresholdPage11"],"heights":["NineCoefficientHeight","NineHeightPage00","NineHeightPage01","NineHeightPage02","NineHeightPage03","NineHeightPage04","NineHeightPage05","NineHeightPage06","NineHeightPage07","NineHeightPage08","NineHeightPage09"]}
modules=groups[sys.argv[1]]
for module in modules:
    source=sources/(module+".lean")
    local=stage/source.name
    shutil.copyfile(source,local)
    command=["lean","-j1","-o",module+".olean",local.name]
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",local.read_text(encoding="utf-8")):
        raise ValueError("Unapproved declaration or proof escape in "+module)
    print("::group::"+module,flush=True)
    digest=hashlib.sha256(local.read_bytes()).hexdigest()
    print(digest+"  "+source.name,flush=True)
    print("+ "+" ".join(command),flush=True)
    run=subprocess.run(command,env=env,cwd=stage,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=run.stdout.decode("utf-8","replace").replace("\r\n","\n")
    print(log,end="",flush=True)
    (results/(module+".log")).write_text(log,encoding="utf-8")
    deps={label: [t.strip() for t in entries.split(",") if t.strip()]
          for label,entries in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
    deps.update({label:[] for label in re.findall(r"'([^']+)' does not depend on any axioms",log)})
    declared=run.returncode==0 and "sorryAx" not in log and "declaration uses" not in log
    if not deps:
        declared=False
    declared=declared and all(set(v)<={"propext","Quot.sound","Classical.choice"} for v in deps.values())
    report["modules"][module]={"source_sha256":digest,"command":command,"exit_code":run.returncode,
                                "axioms":deps,"accepted":declared}
    (results/"nine-star-budgets.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print("Lean exit "+str(run.returncode),flush=True)
    print("::endgroup::",flush=True)
    if not declared:
        sys.exit(1)
