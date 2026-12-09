"""Check the new concrete witnesses and both registered finite implications against the pinned project."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

root=Path.cwd()
work=root/"formal"
source=root/"statements"/"research/math-fleet/workers/w9061635/verification/record-upper-bounds"
out=root/"results"/"finite-semantics"
out.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(["lean","--version"],cwd=work,text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
source_commit=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root/"statements",text=True).strip()
expected={
    "ExplicitRecordUpper":("WilsonUpper",["counts_24","upper_24","counts_25","upper_25"]),
    "ExplicitNext26":("WilsonUpper",["counts_26","upper_26","threshold_le_exact_predecessor","a26_le_exact_predecessor"]),
    "HigherWitnessCriterion":("WilsonHigher",["atLevel_of_wilson","atLevel_iff_wilson","registered_shape","tail_after_two"]),
    "Wilson25NumericCore":("Wilson25ModularSearch",["check_sound","sound","branches"]),
    "Wilson26NumericCore":("Wilson26ModularSearch",["check_sound","sound","branches"]),
    "Level25Canonical":("Wilson25Core",["no_level25_of_reject","wilson_at_24_of_search"]),
    "Level26Canonical":("Wilson26Core",["no_level26_of_reject","wilson_at_25_of_search"])}
depends={"Level25Canonical":["ExplicitRecordUpper","Wilson25NumericCore"],
         "Level26Canonical":["ExplicitRecordUpper","Wilson26NumericCore"]}
built=set()
records=[]
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def save():
    (out/"receipts.json").write_text(json.dumps(records,indent=2)+"\n",encoding="utf8")
for mod,(ns,targets) in expected.items():
    missing=set(depends.get(mod,[]))-built
    if missing:
        records.append({"module":mod,"missing_prerequisites":sorted(missing)})
        save()
        continue
    src=source/(mod+".lean")
    raw=src.read_bytes()
    assert not re.search(rb"(?<!\w)(?:sorry|admit|axiom|unsafe)(?!\w)",raw)
    shutil.copyfile(src,work/src.name)
    shutil.copyfile(src,out/src.name)
    relative=Path(".lake")/"build"/"lib"/"lean"/(mod+".olean")
    command=["lake","env","lean","-j1","-DElab.async=false","-M6500","-DwarningAsError=true",
             "-o",str(relative),src.name]
    t=time.monotonic()
    p=subprocess.run(command,cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    stdout=p.stdout.decode("utf8",errors="replace")
    (out/(mod+".log")).write_bytes(p.stdout)
    receipt={"module":mod,"source_commit":source_commit,"source_sha256":sha(src),"command":command,
             "lean":version,"exit":p.returncode,"seconds":round(time.monotonic()-t,3),"stdout":stdout}
    records.append(receipt)
    save()
    print(mod,p.returncode,stdout,flush=True)
    if p.returncode:continue
    assert "sorryAx" not in stdout
    audited={}
    for short in targets:
        name=ns+"."+short
        m=re.search(re.escape("'"+name+"'")+r" (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)",stdout)
        assert m,(mod,name,stdout)
        axioms=[] if m[1] is None else [x.strip() for x in m[1].split(",")]
        assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
        audited[name]=axioms
    built.add(mod)
    shutil.copyfile(work/relative,out/(mod+".olean"))
    receipt.update(axioms=audited,object_sha256=sha(work/relative))
    save()
if len(built)!=len(expected):raise SystemExit(1)
