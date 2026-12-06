"""Compile the five unchanged public-fork inputs and the exact bridge, then bind the original 25-module result."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

ws = Path(os.environ["GITHUB_WORKSPACE"])
formal = ws / "formal"
results = ws / "results" / "fifth"
results.mkdir(parents=True, exist_ok=True)
here = Path(__file__).resolve().parent
out = formal / ".lake/build/lib/lean"
out.mkdir(parents=True, exist_ok=True)
spec = json.loads((here / "sources.json").read_text(encoding="utf-8"))
rows = json.loads((results/"modules.json").read_text()) if (results/"modules.json").is_file() else []

def compile_module(name, content):
    src = formal / (name + ".lean")
    src.write_bytes(content)
    obj = out / (name + ".olean")
    command = ["lake", "env", "lean", "-j", "2", "-DautoImplicit=true", "-DrelaxedAutoImplicit=true",
               "-o", str(obj), src.name]
    started = datetime.now(timezone.utc).isoformat()
    log = results / (name + ".log")
    print("Checking", name, flush=True)
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
    row = {"module":name, "source_sha256":hashlib.sha256(content).hexdigest(), "command":command,
           "started":started, "finished":datetime.now(timezone.utc).isoformat(), "exit":result.returncode,
           "olean_sha256":hashlib.sha256(obj.read_bytes()).hexdigest() if obj.exists() else None}
    rows.append(row)
    (results / "modules.json").write_bytes((json.dumps(rows,indent=2)+"\n").encode())
    text = log.read_text(encoding="utf-8",errors="replace")
    print(text[-4000:],flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return text

def demand(log, names):
    for name in names:
        expected=f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in " ".join(log.split()):
            raise RuntimeError("Missing canonical axiom report: " + name)

mode=sys.argv[1]
if mode=="components":
    fork_head=subprocess.check_output(["git","rev-parse","HEAD"],cwd=ws/"public-fork",text=True).strip()
    assert fork_head == "f23406421331edab8d05630a459c149eb145769e"
    for data in spec:
        module = "W844Input" + data["name"]
        original = (ws / "public-fork" / data["target"]).read_bytes()
        sha = hashlib.sha256(original).hexdigest()
        blob = hashlib.sha1(b"blob " + str(len(original)).encode() + b"\0" + original).hexdigest()
        assert (sha, blob, len(original)) == (data["sha256"], data["blob"], data["bytes"])
        text = original.decode("utf-8")
        lines = text.splitlines(keepends=True)
        split_at = max(i for i,line in enumerate(lines) if line.startswith("import ")) + 1
        body = "".join(lines[split_at:])
        assert body.count("theorem OMA.solution :") == 1 and "_root_." not in body
        wrapped = "".join(lines[:split_at]) + "\nnamespace " + module + "\n" + body.replace(
            "theorem OMA.solution :", "theorem result :", 1) + "\nend " + module + "\n"
        compile_module(module, wrapped.encode())
    compile_module("W844FifthArithmetic",(here/"Arithmetic.lean").read_bytes())
    log=compile_module("W844FifthBinding",(here/"Binding.lean").read_bytes())
    demand(log, ["W844Fifth.close"])
elif mode=="join":
    report=compile_module("W844FifthClosed",(here/"ClosedCount.lean").read_bytes())
    demand(report, ["W844Fifth.registered","W844Fifth.exact_count"])
else:
    raise ValueError("Expected components or join")
