"""Resume the four remaining declarations from 29 authenticated original Lean objects."""
import hashlib
import json
import os
import shutil
import subprocess
import zipfile
from datetime import datetime, timezone
from pathlib import Path

workspace = Path(os.environ["GITHUB_WORKSPACE"])
formal = workspace / "formal"
here = Path(__file__).resolve().parent
results = workspace / "results" / "fifth-resume"
results.mkdir(parents=True, exist_ok=True)
objects = formal / ".lake/build/lib/lean"
objects.mkdir(parents=True, exist_ok=True)
original_sources = workspace / "original" / "research/math-fleet/workers/w844/publication/e4-closure"
window_sources = workspace / "joined" / "research/math-fleet/workers/w844/alternative/middle-slices/stock/modular"
manifest = json.loads((here / "resume-input.json").read_text(encoding="utf-8"))

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))

def check_source(module, source_hash):
    source = formal / (module + ".lean")
    assert source.is_file(), module
    assert digest(source.read_bytes()) == source_hash, module

def save_rows(name, rows):
    target = results / name
    temporary = target.with_suffix(".tmp")
    temporary.write_text(json.dumps(rows, indent=2) + "\n", encoding="utf-8")
    temporary.replace(target)

version = subprocess.check_output(["lean", "--version"], cwd=formal, text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=formal, text=True).strip() == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=formal / ".lake/packages/mathlib", text=True).strip() == "0df444a360eaa60ab8c11dca51a86af692955474"
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=workspace / "original", text=True).strip() == manifest["original_head"]
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=workspace / "public-fork", text=True).strip() == "f23406421331edab8d05630a459c149eb145769e"
assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=workspace / "joined", text=True).strip() == "34895fbd05be8c9e1fc5a6e7ca6de433551ccd23"

archive = results / "original-checkpoint.zip"
with archive.open("wb") as stream:
    subprocess.run(["gh", "api", "repos/tharunekam/math-work/actions/artifacts/" + str(manifest["artifact_id"]) + "/zip"], stdout=stream, check=True)
assert digest(archive.read_bytes()) == manifest["artifact_sha256"]

for entry in read_json(original_sources / "sources.json"):
    module = "W844Input" + entry["name"]
    data = (workspace / "public-fork" / entry["target"]).read_bytes()
    assert (len(data), digest(data), hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()) == (entry["bytes"], entry["sha256"], entry["blob"])
    lines = data.decode("utf-8").splitlines(keepends=True)
    end_imports = max(i for i, line in enumerate(lines) if line.startswith("import ")) + 1
    body = "".join(lines[end_imports:])
    assert body.count("theorem OMA.solution :") == 1 and "_root_." not in body
    wrapped = "".join(lines[:end_imports]) + "\nnamespace " + module + "\n" + body.replace("theorem OMA.solution :", "theorem result :", 1) + "\nend " + module + "\n"
    (formal / (module + ".lean")).write_bytes(wrapped.encode("utf-8"))
for module, filename in [("W844FifthArithmetic", "Arithmetic.lean"), ("W844FifthBinding", "Binding.lean"), ("W844FifthClosed", "ClosedCount.lean")]:
    (formal / (module + ".lean")).write_bytes((original_sources / filename).read_bytes())
subprocess.run(["node", str(window_sources / "materialize.cjs"), str(formal)], check=True)

reused = []
with zipfile.ZipFile(archive) as original:
    original_prewarm = json.loads(original.read("prewarm.json"))
    current_prewarm = read_json(workspace / "results/prewarm.json")
    assert current_prewarm["exit"] == original_prewarm["exit"] == 0
    assert current_prewarm["predecessors"] == original_prewarm["predecessors"]
    expected_rows = json.loads(original.read("fifth/modules.json")) + json.loads(original.read("windows/modules.json"))
    assert expected_rows == manifest["accepted_modules"]
    for row in expected_rows:
        assert row["exit"] == 0
        module = row["module"]
        check_source(module, row["source_sha256"])
        data = original.read("fifth-objects/" + module + ".olean")
        assert digest(data) == row["olean_sha256"], module
        (objects / (module + ".olean")).write_bytes(data)
        reused.append(row)
    for name in original.namelist():
        if name.endswith(".log") or name in ("fifth/modules.json", "windows/modules.json", "prewarm.json", "lean-version.txt", "mathlib.sha"):
            target = results / "original" / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(original.read(name))
save_rows("reused-modules.json", reused)
assert len(reused) == 29
reused_names = {row["module"] for row in reused}
new_rows = []

def compile_module(module, expected_hash):
    source = formal / (module + ".lean")
    check_source(module, expected_hash)
    target = objects / (module + ".olean")
    command = ["lake", "env", "lean", "-j", "2", "-DautoImplicit=true", "-DrelaxedAutoImplicit=true", "-o", str(target), source.name]
    log = results / (module + ".log")
    started = datetime.now(timezone.utc).isoformat()
    print("Checking", module, flush=True)
    with log.open("wb") as stream:
        process = subprocess.run(command, cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
    text = log.read_text(encoding="utf-8")
    row = {"module": module, "source_sha256": expected_hash, "command": command, "started": started,
           "finished": datetime.now(timezone.utc).isoformat(), "exit": process.returncode,
           "olean_sha256": digest(target.read_bytes()) if process.returncode == 0 and target.is_file() else None}
    new_rows.append(row)
    save_rows("new-modules.json", new_rows)
    print(text[-4000:], flush=True)
    process.check_returncode()
    return text

windows = read_json(window_sources / "modules.json")["modules"]
pending = [entry for entry in windows if entry["name"] not in reused_names]
assert [entry["name"] for entry in pending] == manifest["remaining"][:-1]
for entry in pending:
    text = compile_module(entry["name"], entry["sha256"])
    declaration = {"W844JoinedWindow2": "window2", "W844JoinedBoth": "both"}.get(entry["name"])
    if declaration:
        assert "'W844JoinedValues." + declaration + "' depends on axioms: [propext, Classical.choice, Quot.sound]" in " ".join(text.split())
text = compile_module("W844FifthClosed", digest((original_sources / "ClosedCount.lean").read_bytes()))
for declaration in ["W844Fifth.registered", "W844Fifth.exact_count"]:
    assert "'" + declaration + "' depends on axioms: [propext, Classical.choice, Quot.sound]" in " ".join(text.split())
save_rows("completion.json", {"accepted": True, "original_artifact": manifest["artifact_id"], "original_sha256": manifest["artifact_sha256"],
    "lean": version, "reused": len(reused), "new": len(new_rows), "theorems": ["W844Fifth.registered", "W844Fifth.exact_count"],
    "exact_count": {"argument": 30110134441897, "prime_counting": 1003670521508}})
