"""Check every dependency and exported axiom report using the unmodified stock Lean kernel."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

root, project, out = (Path(arg).resolve() for arg in sys.argv[1:4])
out.mkdir(parents=True, exist_ok=True)
formal = Path(sys.argv[4]).resolve()
lib = formal / ".lake/build/lib/lean"
assert lib.is_dir()
spec = json.loads((project / "canonical-manifest.json").read_text(encoding="utf-8"))
commit = subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()
assert commit == os.environ["GITHUB_SHA"]
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=formal,text=True).strip()==spec["formal"]
assert subprocess.check_output(["git","rev-parse","HEAD:FormalConjectures/Other/Rule30.lean"],cwd=formal,text=True).strip()==spec["canonical_blob"]
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=formal/".lake/packages/mathlib",text=True).strip()==spec["mathlib"]
git_reduction = subprocess.check_output(["git","rev-parse","HEAD:"+spec["modules"]["W51OriginalR2"]["path"]],cwd=root,text=True).strip()
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert git_reduction == spec["reduction_blob"]
assert spec["compiler"] in version and "4.33.1" in version
allowed = {"propext", "Quot.sound", "Classical.choice"}
records = {}
def sha(data):
    return hashlib.sha256(data).hexdigest()
def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
def save():
    result = {"source_commit":commit, "lean_version":version, "upstream_main":spec["main"], "catalogue_blob":spec["catalogue_blob"], "formal_commit":spec["formal"], "mathlib_commit":spec["mathlib"], "canonical_blob":spec["canonical_blob"], "reduction_blob":spec["reduction_blob"], "modules":records,
              "archive_sha256":spec["archive_sha256"], "release":spec["archive"]}
    (out/"checker.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
for name, item in spec["modules"].items():
    data = subprocess.check_output(["git","cat-file","blob","HEAD:"+item["path"]],cwd=root)
    assert git_blob(data) == item["git"] and sha(data) == item["sha256"], name
    assert not re.search(rb"\b(?:sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s",data,re.M)
    imports = [x.decode() for x in re.findall(rb"^(?:(?:public|private|meta)\s+)*import(?:\s+all)?\s+([\w.]+)",data,re.M)]
    assert all(dep in spec["external_imports"] or dep in records for dep in imports), (name,imports)
    dependencies = [x for x in imports if x in records]
    source = out / (name+".lean")
    source.write_bytes(data)
    path = formal / (name+".lean")
    assert not path.exists() and not (lib/(name+".olean")).exists()
    path.write_bytes(data)
    cmd = ["lake","env","lean","-j1","--json","-o",str(lib/(name+".olean")),name+".lean"]
    r = {"source_git":git_blob(data),"source_sha256":sha(data),"dependencies":dependencies,
         "expected_exports":item["exports"],"command":cmd,"passed":False}
    records[name] = r
    failed = [x for x in dependencies if not records[x]["passed"]]
    if failed:
        r["blocked_by"]=failed
        save()
        continue
    start = time.monotonic()
    try:
        done = subprocess.run(cmd,cwd=formal,env=os.environ.copy(),
                              capture_output=True,timeout=3000)
        code,stdout,stderr = done.returncode,done.stdout,done.stderr
    except subprocess.TimeoutExpired as exc:
        code,stdout,stderr = 124,exc.stdout or b"",exc.stderr or b""
    (out/(name+".stdout")).write_bytes(stdout)
    (out/(name+".stderr")).write_bytes(stderr)
    messages,axioms=[],{}
    for line in stdout.splitlines():
        if not line.strip():
            continue
        try:
            message=json.loads(line)
        except ValueError:
            messages.append({"unparsed":line.decode(errors="replace")})
            continue
        if message.get("severity") in ("warning","error"):
            messages.append(message)
        body=message.get("data","")
        none=re.fullmatch(r"'([^']+)' does not depend on any axioms",body,re.S)
        some=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",body,re.S)
        if none:
            axioms[none[1]]=[]
        if some:
            axioms[some[1]]=[x.strip() for x in some[2].split(",") if x.strip()]
    obj=lib/(name+".olean")
    if obj.exists() and obj.stat().st_size>0:
        shutil.copyfile(obj,out/(name+".olean"))
    count=obj.stat().st_size if obj.exists() else 0
    passed=(code==0 and not stderr and not messages and count>0
            and set(item["exports"])==set(axioms) and all(set(v)<=allowed for v in axioms.values()))
    r.update(exit=code,seconds=round(time.monotonic()-start,3),stdout_sha256=sha(stdout),
             stderr_sha256=sha(stderr),diagnostics=messages,axioms=axioms,olean_bytes=count,
             olean_sha256=sha(obj.read_bytes()) if count else None,passed=passed)
    print(name,code,passed,messages,flush=True)
    print('W51_EXPANSION_RECORD '+name+' '+json.dumps(r,sort_keys=True),flush=True)
    print('W51_EXPANSION_STDOUT '+name+' '+stdout.hex(),flush=True)
    print('W51_EXPANSION_STDERR '+name+' '+stderr.hex(),flush=True)
    save()
raise SystemExit(0 if all(r["passed"] for r in records.values()) else 1)
