"""Reconstruct the two endpoint ranks, all five exact counts, and the registered absolute bounds."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
workspace = Path(os.environ["GITHUB_WORKSPACE"])
formal = workspace / "formal"
objects = formal / ".lake/build/lib/lean"
logs = workspace / "results/absolute-bounds"
logs.mkdir(parents=True, exist_ok=True)
objects.mkdir(parents=True, exist_ok=True)
modules = []

def checked_source(data):
    content = (workspace / data.get("checkout", "work") / data["path"]).read_bytes()
    digest = hashlib.sha256(content).hexdigest()
    blob = hashlib.sha1(b"blob " + str(len(content)).encode("ascii") + b"\0" + content).hexdigest()
    assert (blob, digest, len(content)) == (data["blob"], data["sha256"], data["bytes"]), data["target"]
    return content

def compile_module(name, source):
    path = formal / (name + ".lean")
    path.write_bytes(source)
    target = objects / (name + ".olean")
    command = ["lake", "env", "lean", "-j", "2", "-DautoImplicit=true", "-DrelaxedAutoImplicit=true",
               "-o", str(target), path.name]
    log = logs / (name + ".log")
    print(f"Checking {name}", flush=True)
    with log.open("wb") as stream:
        process = subprocess.run(command, cwd=formal, stdout=stream, stderr=subprocess.STDOUT)
    report = log.read_text(encoding="utf-8", errors="replace")
    modules.append({"module": name, "source_sha256": hashlib.sha256(source).hexdigest(),
                    "command": command, "exit": process.returncode,
                    "olean_sha256": hashlib.sha256(target.read_bytes()).hexdigest() if target.exists() else None})
    (logs / "modules.json").write_text(json.dumps(modules, indent=2) + "\n", encoding="utf-8")
    print(report[-2000:], flush=True)
    process.check_returncode()
    return report

def compile_proof(name, data):
    original = checked_source(data).decode("utf-8")
    lines = original.splitlines(keepends=True)
    cut = max(i for i, line in enumerate(lines) if line.startswith("import ")) + 1
    body = "".join(lines[cut:])
    assert body.count("theorem OMA.solution :") == 1 and "_root_." not in body, data["target"]
    code = ("".join(lines[:cut]) + "\nnamespace " + name + "\n"
            + body.replace("theorem OMA.solution :", "theorem result :", 1) + "\nend " + name + "\n")
    compile_module(name, code.encode("utf-8"))

def require_axioms(report, name):
    normalized = " ".join(report.split())
    expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    assert expected in normalized, (name, normalized[-2000:])

def check_assembly(module, file, declarations):
    report = compile_module(module, file.read_bytes())
    for declaration in declarations:
        require_axioms(report, declaration)

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--scope", required=True, choices=["first", "second", "whole", "exclusions"])
scope = parser.parse_args().scope
first = here.parent / "e3-closure"
sources = json.loads((here / "sources.json").read_text(encoding="utf-8"))
if scope in ("first", "whole", "exclusions"):
    for data in json.loads((first / "sources.json").read_text(encoding="utf-8")):
        compile_proof("W844Input" + data["name"], data)
    compile_module("W844ExactEndpoint", (first / "ExactEndpoint.lean").read_bytes())
    check_assembly("W844ClosedCount", first / "ClosedCount.lean",
                   ["W844Closure.registered", "W844Closure.exact_count"])
if scope in ("second", "whole", "exclusions"):
    for data in sources["proofs"]:
        if data["module"].startswith("W844Second"):
            compile_proof(data["module"], data)
    compile_module("W844SecondExactEndpoint", (here / "ExactEndpoint.lean").read_bytes())
    check_assembly("W844SecondClosedCount", here / "ClosedCount.lean",
                   ["W844SecondClosure.registered", "W844SecondClosure.exact_count"])
if scope in ("whole", "exclusions"):
    for data in sources["proofs"]:
        if data["module"].startswith("W844Small"):
            compile_proof(data["module"], data)
    check_assembly("W844ClosedAbsoluteBounds", here / "ClosedAbsoluteBounds.lean",
                   ["W844AbsoluteBounds.complete", "W844AbsoluteBounds.exact_counts"])
if scope == "exclusions":
    canonical = json.loads((here / "canonical-proofs.json").read_text(encoding="utf-8"))
    for data in canonical["canonical_proofs"]:
        compile_proof(data["module"], {**data, "checkout": "canonical", "path": data["target"]})
    check_assembly("W844AllExclusions", here / "AllExclusions.lean",
                   ["W844AbsoluteBounds.eight_counts", "W844AbsoluteBounds.all_bounds",
                    "W844AbsoluteBounds.all_exclusions"])
