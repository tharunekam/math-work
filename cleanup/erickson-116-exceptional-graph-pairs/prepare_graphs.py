"""Attach the generated graph modules to the pinned W842 verification environment."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import generate

packet = Path("evidence/cleanup/erickson-116-exceptional-graph-pairs")
original = Path("witnesses/research/math-fleet/workers/w842/support/balanced-low-targets/witnesses.json")
expected_head = "796ca55cc19016987a9b75f19d710736cda70b9f"
head = subprocess.check_output(["git", "-C", "witnesses", "rev-parse", "HEAD"], text=True).strip()
if head != expected_head:
    raise ValueError("unrecognized witness commit")
expected = json.loads((packet / "inputs.json").read_bytes())
with TemporaryDirectory() as tmp:
    written = Path(tmp)
    if generate(original, written) != expected:
        raise ValueError("independently regenerated module manifest differs")
    for name in expected["files"]:
        if (written / name).read_bytes() != (packet / "lean" / name).read_bytes():
            raise ValueError(f"source differs from the published graph witness: {name}")

formal = Path("formal")
result = Path("result")
base_inputs = json.loads((result / "input.json").read_bytes())
core = {"XorArithmetic", "SevenFiniteCore", "ThreeStandalone", "HomogeneousAvoid"}
modules = [m for m in base_inputs["modules"] if m["name"] in core]
if len(modules) != 4:
    raise ValueError("missing a pinned W842 prerequisite")
allowed = set(core) | set(expected["modules"])
for name in expected["modules"]:
    filename = name + ".lean"
    src = (packet / "lean" / filename).read_bytes()
    imports = [s.split()[1] for s in src.decode().splitlines() if s.startswith("import ")]
    if not set(imports) <= {m["name"] for m in modules}:
        raise ValueError(f"unknown or out-of-order import in {filename}")
    modules.append({"name": name, "dependencies": imports, "sha256": sha256(src).hexdigest()})
for p in (result / "sources").glob("*.lean"):
    if p.stem not in allowed and p.stem != "Audit":
        p.unlink()
for filename in expected["files"]:
    for destination in (formal, result / "sources"):
        shutil.copyfile(packet / "lean" / filename, destination / filename)
(formal / "check_modules.json").write_text(json.dumps(modules))
(result / "input.json").write_text(json.dumps({
    "commit": os.environ["GITHUB_SHA"], "witness_commit": head, "witness_sha256": sha256(original.read_bytes()).hexdigest(),
    "native_base": "baf1c20bea94f7f208409ac1c1f30536b9f0767f", "canonical": base_inputs["canonical"],
    "formal": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"], "ancestors": base_inputs["ancestors"],
    "modules": modules, "graphs": expected,
}, indent=2) + "\n")
