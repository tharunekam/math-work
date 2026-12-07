"""Check the finite-certificate implication before measuring the full closed theorem on the same setup."""
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import time

root = Path.cwd()
formal = root / "formal"
canonical = root / "canonical"
out = root / "result" / "structural"
out.mkdir(parents=True, exist_ok=True)
area = root / "evidence/research/math-fleet/workers/w402/unseeded-pair/memo/positive-subgraphs/complete-closure/semantics"
record = json.loads((area / "source-map.json").read_bytes())
source = area / "GraphCertificate.lean"
binary = Path(os.environ["W402_LEAN_BIN"])
env = dict(os.environ, PATH=str(binary)+os.pathsep+os.environ["PATH"])
digest = lambda data: hashlib.sha256(data).hexdigest()
steps = {}
def save():
    (out / "receipt.json").write_text(json.dumps({
        "source_sha256":record["semantic_sha256"], "parent":"OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1",
        "source_role":"Structural implication with an explicit finite certificate parameter.",
        "steps":steps}, indent=2)+"\n",encoding="utf-8")
def run(name, argv, limit):
    command = list(map(str,argv))
    start=time.monotonic()
    try:
        proc=subprocess.run(command,cwd=formal,env=env,capture_output=True,timeout=limit)
        code,stdout,stderr=proc.returncode,proc.stdout,proc.stderr
    except subprocess.TimeoutExpired as err:
        code,stdout,stderr=124,err.stdout or b"",err.stderr or b""
    (out/(name+".stdout")).write_bytes(stdout)
    (out/(name+".stderr")).write_bytes(stderr)
    steps[name]={"command":command,"exit":code,"seconds":round(time.monotonic()-start,3),
                 "stdout_sha256":digest(stdout),"stderr_sha256":digest(stderr)}
    save()
    if code:
        print((stdout+stderr)[-12000:].decode("utf-8","replace"),flush=True)
        raise SystemExit(code)
    return stdout,stderr

if digest(source.read_bytes()) != record["semantic_sha256"]:
    raise ValueError("structural proof bytes changed")
run("reproduce",["node",area/"reproduce.mjs"],60)
lean,lake=binary/"lean.exe",binary/"lake.exe"
version,_=run("compiler",[lean,"--version"],20)
if b"4.33.1" not in version or b"819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError("unexpected compiler")
lakefile=formal/"lakefile.toml"
text=lakefile.read_text(encoding="utf-8")
for folder,library in [("reductions","OMAReductions"),("statements","OMAStatements")]:
    if not (canonical/folder).is_dir():
        continue
    (formal/library).mkdir(exist_ok=True)
    name='name = "'+library+'"'
    globs='globs = ["'+library+'.+"]'
    options='leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }'
    if name not in text:
        text+='\n[[lean_lib]]\n'+name+'\n'+globs+'\n'+options+'\n'
    elif globs+'\n'+options not in text:
        text=text.replace(globs+'\n',globs+'\n'+options+'\n',1)
lakefile.write_text(text,encoding="utf-8",newline="\n")
module="OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1"
run("stage",[lean,"--run",canonical/"tools/oma_stage.lean",canonical,module],120)
run("parent",[lake,"build",module],1200)
obj=out/"GraphCertificate.olean"
obj.unlink(missing_ok=True)
stdout,stderr=run("kernel",[lake,"env","lean","-j1","--root="+str(area),"-o",obj,source],900)
reports={}
for decl in record["expected_exports"]:
    pattern=r"'"+re.escape(decl)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    match=re.search(pattern,stdout.decode("utf-8","replace"))
    reports[decl]=None if match is None else sorted(x.strip() for x in (match.group(1) or "").split(",") if x.strip())
data=obj.read_bytes() if obj.is_file() else b""
complete=len(data)>=104 and len(data)==struct.unpack_from("<Q",data,88)[0]-struct.unpack_from("<Q",data,80)[0]+56
passed=complete and not stderr and all(x is not None and set(x)<={"propext","Classical.choice","Quot.sound"} for x in reports.values())
steps["kernel"].update({"passed":passed,"axioms":reports,"olean_complete":complete,"olean_sha256":digest(data) if data else None})
save()
print(json.dumps(steps["kernel"]),flush=True)
if not passed:
    raise SystemExit(1)
