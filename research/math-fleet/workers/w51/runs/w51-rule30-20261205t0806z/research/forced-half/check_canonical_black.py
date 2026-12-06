"""Compile the canonical singleton specialization using original stock helper objects."""
from pathlib import Path
from hashlib import sha1,sha256
import json
import os
import re
import shutil
import subprocess
import sys

out=Path(os.environ["GITHUB_WORKSPACE"])/"results"
evidence=out.parent/"evidence"
module=sys.argv[1] if len(sys.argv)>1 else "W51SingletonBlackRun"
targets={
    "W51SingletonBlackRun":("W51ForcedPhysicalBlackRun","canonical-black-run",
        ["W51.SingletonBlackRun.center_clock","W51.SingletonBlackRun.center_row_after_run"]),
    "W51ScreenedReduction":("W51WallR2ClassClock","canonical-screened",
        ["W51.ScreenedReduction.arithmetic_of_histories","W51.ScreenedReduction.root_of_histories","W51.ScreenedReduction.root_of_class_clocks"]),
    "W51ReachableReduction":("W51WallGridCertificate","canonical-reachable",
        ["W51.ReachableReduction."+n for n in ("physical_seed","no_white_tail","western_in_cover","root_of_reachable","root_of_cover","western_in_grid","root_of_grid")]),
}
required,result_name,exports=targets[module]
path=Path("research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate/canonical-black-run")/(module+".lean")
commit=os.environ["GITHUB_SHA"]
source=(evidence/path).read_bytes()
oid=sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()
assert subprocess.check_output(["git","-C",str(evidence),"rev-parse",commit+":"+str(path)],text=True).strip()==oid
assert not re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b",source)
core=json.loads((out/"core/receipt.json").read_bytes())
assert core["passed"] and core["source_commit"]==commit and required in core["files"]
target=Path(".lake/build/lib/lean")
target.mkdir(parents=True,exist_ok=True)
for name,entry in core["files"].items():
    old=out/"core/compiled"/(name+".olean")
    assert entry["passed"] and entry["exit"]==0 and not entry["diagnostics"]
    assert sha256(old.read_bytes()).hexdigest()==entry["olean_sha256"]
    if (target/old.name).exists():
        assert sha256((target/old.name).read_bytes()).hexdigest()==entry["olean_sha256"]
    else:
        shutil.copyfile(old,target/old.name)
prefix=source+b"\n"
start=prefix.count(b"\n")+1
body=prefix+"".join("#print axioms _root_."+d+"\n" for d in exports).encode()
Path(module+".lean").write_bytes(body)
(out/(module+".source.lean")).write_bytes(source)
(out/(module+".audit.lean")).write_bytes(body)
cmd=["lake","env","lean","-j1","--json","-o",str(target/(module+".olean")),module+".lean"]
proc=subprocess.run(cmd,capture_output=True)
(out/(module+".stdout")).write_bytes(proc.stdout)
(out/(module+".stderr")).write_bytes(proc.stderr)
diagnostics=[]
reports={}
for line in proc.stdout.splitlines():
    entry=json.loads(line)
    if entry.get("severity") in ("warning","error"):
        diagnostics.append(entry)
        print(entry,flush=True)
    pos=entry.get("pos",{})
    i=pos.get("line",0)-start
    if entry.get("severity")!="information" or pos.get("column")!=0 or not 0<=i<len(exports):
        continue
    decl=exports[i]
    data=entry["data"]
    if data==f"'{decl}' does not depend on any axioms":
        axioms=[]
    else:
        match=re.fullmatch(re.escape("'"+decl+"' depends on axioms: ")+r"\[([^\]]*)\]",data,re.S)
        assert match
        axioms=[a.strip() for a in match[1].split(",") if a.strip()]
    assert decl not in reports
    reports[decl]=axioms
obj=target/(module+".olean")
passed=(proc.returncode==0 and not proc.stderr and not diagnostics and set(reports)==set(exports)
        and all(set(a)<={"propext","Classical.choice","Quot.sound"} for a in reports.values())
        and obj.is_file() and obj.stat().st_size>0)
receipt={"run":os.environ["GITHUB_RUN_ID"],"source_commit":commit,"git_blob":oid,
    "formal_commit":os.environ["FORMAL_COMMIT"],"mathlib_commit":os.environ["MATHLIB_COMMIT"],
    "lean":(out/"lean-version.txt").read_text().strip(),"source_sha256":sha256(source).hexdigest(),
    "command":cmd,"exit":proc.returncode,"axioms":reports,"diagnostics":diagnostics,"passed":passed,
    "olean_sha256":sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None,"root_proved":False}
(out/(result_name+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,sort_keys=True))
raise SystemExit(0 if passed else 1)
