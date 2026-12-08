"""Compile and independently replay exact, blob-bound Lean certificate modules.

The request contains source paths and hashes, in dependency order. A failed
module prevents its group being reported as accepted and does not erase
earlier verified groups.
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from zipfile import ZipFile

ROOT=Path.cwd().resolve()
PACKET=ROOT/'verification/erdos1052/prime41-tail/finite-classification-4763'
REQUEST=json.loads((PACKET/'request.json').read_bytes())
OUT=ROOT/'native-results'
PROJECT=OUT/'modules'
PROJECT.mkdir(parents=True,exist_ok=True)
ENV=dict(os.environ,LEAN_PATH=str(PROJECT),LEAN_NUM_THREADS="1")
LEAN_SHA="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
VERSION=subprocess.check_output(["lean","--version"],text=True).strip()
if "4.33.1" not in VERSION or LEAN_SHA not in VERSION:
    raise ValueError("wrong Lean release: "+VERSION)
print(VERSION,flush=True)

def run(args, log):
    started=time.monotonic()
    with log.open("wb") as out:
        done=subprocess.run(args,cwd=PROJECT,env=ENV,stdout=out,stderr=subprocess.STDOUT)
    return dict(command=args,exit_code=done.returncode,seconds=round(time.monotonic()-started,2))

def save(path, data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")

archive=ZipFile(PACKET/'native-inputs.zip')
if sha256((PACKET/'native-inputs.zip').read_bytes()).hexdigest()!=REQUEST['archive_sha256']:
    raise ValueError("native input archive does not match the request")
failures=[]
for group, modules in REQUEST["groups"].items():
    group_dir=OUT/group
    group_dir.mkdir(exist_ok=True)
    entries=[]
    for item in modules:
        path=Path(item["path"]);raw=archive.read(item["path"])
        if sha256(raw).hexdigest()!=item["sha256"]:
            raise ValueError("source hash mismatch: "+str(path))
        name=path.stem
        (PROJECT/path.name).write_bytes(raw)
        row=dict(module=name,path=item["path"],sha256=item["sha256"])
        row["compile"]=run(["lean","-j","1","-o",name+".olean",path.name],group_dir/(name+".compile.log"))
        if row["compile"]["exit_code"]==0:
            row["kernel"]=run(["leanchecker","-v",name],group_dir/(name+".kernel.log"))
        entries.append(row)
        save(group_dir/'verdict.json',dict(group=group,lean=VERSION,commit=os.environ["GITHUB_SHA"],modules=entries))
        if row["compile"]["exit_code"] or row.get("kernel",{}).get("exit_code",1):
            failures.append([group,name])
            print(group,name,"failed",flush=True)
            break
        print(group,name,"passed",flush=True)
    if len(entries) == len(modules) and not any(row[0]==group for row in failures):
        audit=REQUEST.get("audits",{}).get(group,[])
        if not audit:
            continue
        audit_path=PROJECT/("Audit_"+group+".lean")
        audit_path.write_text("".join("import "+m["path"].split("/")[-1][:-5]+"\n" for m in modules)
                              + "".join("#print axioms "+name+"\n" for name in audit))
        audit_log=group_dir/"axioms.log"
        outcome=run(["lean","-j","1",audit_path.name],audit_log)
        report=audit_log.read_text()
        approved={"propext","Quot.sound","Classical.choice"}
        for target in audit:
            entry=re.search(r"'"+re.escape(target)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report)
            if entry is None or (entry.group(1) and set(x.strip() for x in entry.group(1).split(","))-approved):
                failures.append([group,"axiom audit",target])
        if outcome["exit_code"]:
            failures.append([group,"audit process"])
        save(group_dir/"audit.json",outcome)
save(OUT/'summary.json',dict(lean=VERSION,commit=os.environ["GITHUB_SHA"],failures=failures))
sys.exit(1 if failures else 0)
