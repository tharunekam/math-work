"""Compile the exact registered inputs and the independently hashed research sources on macOS."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from zipfile import ZipFile

w = Path(os.environ["GITHUB_WORKSPACE"])
project, canonical, results = w/"formal", w/"canonical", w/"result"/"research"
packet = Path(__file__).resolve().parent
results.mkdir(parents=True, exist_ok=True)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def write(name, value):
    (results/name).write_text(json.dumps(value, indent=2)+"\n")
def checked(stem, cmd):
    start = time.monotonic()
    with (results/(stem+".log")).open("wb") as log:
        sub = subprocess.run(cmd, cwd=project, stdout=log, stderr=subprocess.STDOUT)
    value = {"command":cmd, "exit":sub.returncode, "elapsed":round(time.monotonic()-start, 3)}
    write(stem+".json", value)
    if sub.returncode:
        print((results/(stem+".log")).read_text(errors="replace")[-5500:], flush=True)
    return sub.returncode

if not sys.argv[1:]:
    def head(path):
        return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    assert head(canonical) == "05f9da0fc5dd66545667fa0dc84187ca9a998b27"
    assert head(project) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert head(project/".lake"/"packages"/"mathlib") == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in subprocess.check_output(["lean", "--version"], cwd=project, text=True)
    registered = {
        "statements/oeis-a239207.lean": ("OMAStatements/S_oeis_a239207.lean", "94d48d4646fe8451a587035531cf02a47df68fc1"),
        "reductions/oeis-a239207.R1.lean": ("OMAReductions/R_oeis_a239207_R1.lean", "c80fb6eaa0f10c01cae425e43314bccfeac3a14d"),
    }
    for path, (dst, blob) in registered.items():
        data = (canonical/path).read_bytes()
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+bytes([0])+data).hexdigest() == blob
        target = project/dst
        target.parent.mkdir(exist_ok=True)
        if target.exists():
            assert target.read_bytes() == data
        else:
            target.write_bytes(data)
    config = project/"lakefile.toml"
    base = config.read_text()
    for group in ("OMAReductions", "OMAStatements"):
        if f'name = "{group}"' not in base:
            base += f'\n[[lean_lib]]\nname = "{group}"\nglobs = ["{group}.+"]\nleanOptions = {{ autoImplicit = true, relaxedAutoImplicit = true }}\n'
    if base != config.read_text():
        config.write_text(base)
    checked("canonical-R1", ["lake", "build", "OMAReductions.R_oeis_a239207_R1"])
    index = json.loads((packet/"source-index.json").read_bytes())
    parts = []
    for piece in index["pieces"]:
        raw = (packet/piece["name"]).read_bytes()
        assert sha(raw)==piece["sha256"] and len(raw)==piece["bytes"]
        parts.append(raw)
    raw = b"".join(parts)
    assert sha(raw)==index["sha256"]
    with ZipFile(io.BytesIO(raw)) as z:
        manifest = json.loads(z.read("manifest.json"))
        assert set(z.namelist())=={"manifest.json"}|{m+".lean" for m in manifest["order"]}
        for m in manifest["order"]:
            assert re.fullmatch("[A-Za-z0-9_]+", m)
            data=z.read(m+".lean")
            assert sha(data)==manifest["sha256"][m]
            (project/(m+".lean")).write_bytes(data)
    write("manifest.json",manifest)
    cmd=["lake","env",sys.executable,str(Path(__file__).resolve()),"compile"]
    sys.exit(subprocess.run(cmd,cwd=project).returncode)

manifest = json.loads((results/"manifest.json").read_bytes())
lib=project/".lake"/"build"/"lib"/"lean"
lib.mkdir(parents=True,exist_ok=True)
os.environ["LEAN_PATH"]=str(lib)+os.pathsep+os.environ.get("LEAN_PATH","")
status={}
for m in manifest["order"]:
    deps=re.findall(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)",(project/(m+".lean")).read_text(),re.M)
    missing=[d for d in deps if d in status and status[d]!="accepted"]
    if missing:
        status[m]="blocked on "+", ".join(missing)
        continue
    if checked(m+"-compiler",["lean","-j1","-DElab.async=false","-DwarningAsError=true","-o",str(lib/(m+".olean")),m+".lean"]):
        status[m]="compiler failure"
        continue
    if checked(m+"-kernel",["leanchecker",m]):
        status[m]="kernel failure"
        continue
    status[m]="accepted"
    print(m, status[m], flush=True)
    write("modules.json",status)
audit={}
for m,names in manifest["targets"].items():
    audit[m]={"status":status[m],"axioms":{}}
    if status[m]!="accepted":continue
    output=(results/(m+"-compiler.log")).read_text()
    for name in names:
        eq=re.search(re.escape(name)+r"'? depends on axioms:\s*\[([^\]]*)\]",output)
        if eq: axioms={v.strip() for v in eq.group(1).split(",") if v.strip()}
        else:
            assert re.search(re.escape(name)+r"'? does not depend on any axioms",output),name
            axioms=set()
        assert axioms<={"propext","Classical.choice","Quot.sound"}
        audit[m]["axioms"][name]=sorted(axioms)
write("target-verdicts.json",audit)
sys.exit(0 if all(v["status"]=="accepted" for v in audit.values()) else 1)
