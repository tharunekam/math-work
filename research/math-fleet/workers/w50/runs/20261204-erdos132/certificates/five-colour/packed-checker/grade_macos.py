import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

current, basis, out = map(lambda s:Path(s).resolve(),sys.argv[1:4])
out.mkdir(parents=True,exist_ok=True)
cdir = "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/"
byname = {p.stem:p for p in (basis/cdir).rglob("*.lean")}
for sub in ["five-colour/dense-nine/rare-deletions","five-colour/dense-nine/red-mask-reduction",
            "five-colour/four-colour-amalgamation","five-colour/packed-checker"]:
    for p in (current/cdir/sub).glob("*.lean"):byname[p.stem]=p
roots=["PackedDigits","FiveColourTenHistogram","PackedIndices","RedSpokeTrial","NinePhysicalTally","NineMaskEncoding","DoubleTriangleCover"]
rec={"lean":subprocess.check_output(["lean","--version"],text=True).strip(),"roots":roots,"modules":[]}
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in rec["lean"]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp)
    env=dict(os.environ,LEAN_PATH=str(root))
    checked=set()
    def grade(name):
        if name in checked:return
        path=byname[name]
        source=path.read_text(encoding="utf-8")
        for dep in re.findall(r"^(?:public )?import ([A-Za-z][\w.]*)",source,re.M):
            if dep in byname:grade(dep)
            elif not (dep.startswith("Init") or dep.startswith("Std")):raise ValueError((name,dep))
        assert not re.search(r"\b(unsafe|native_decide|admit|sorry|axiom)\b",source),name
        shutil.copy2(path,root/path.name)
        cmd=["lean","-j1","-o",name+".olean",path.name]
        proc=subprocess.run(cmd,env=env,cwd=root,text=True,encoding="utf-8",errors="replace",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(name,proc.returncode,proc.stdout,flush=True)
        (out/(name+".log")).write_text(proc.stdout,encoding="utf-8")
        row={"name":name,"source":sha(path),"command":cmd,"exit":proc.returncode,"stdout":proc.stdout}
        if proc.returncode==0:row["object"]=sha(root/(name+".olean"))
        rec["modules"].append(row)
        (out/"kernel.json").write_text(json.dumps(rec,indent=2)+"\n")
        proc.check_returncode()
        for th in re.findall(r"^#print axioms ([\w.]+)",source,re.M):
            lines=[line for line in proc.stdout.splitlines() if "'"+th+"'" in line]
            assert len(lines)==1 and "sorryAx" not in lines[0],(name,th,lines)
            if "depends on axioms:" in lines[0]:
                used=set(re.findall(r"[\w.]+",lines[0].split("[",1)[1].split("]",1)[0]))
                assert used<={"propext","Classical.choice","Quot.sound"},lines[0]
            else:assert "does not depend on any axioms" in lines[0]
        checked.add(name)
    for name in roots:grade(name)
