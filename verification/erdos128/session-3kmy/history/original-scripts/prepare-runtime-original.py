"""Build the mathlib environment from the exact Formal Conjectures package manifest."""
import json
import os
from pathlib import Path
import subprocess

root = Path.cwd()
formal = root / "formal"
result = root / "result"
result.mkdir(exist_ok=True)
pins = json.loads(Path(__file__).with_name("bindings.json").read_bytes())

def run(label, command, *, required=True):
    proc = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (result / (label + ".log")).write_bytes(proc.stdout)
    print(label, proc.returncode, flush=True)
    if required:
        proc.check_returncode()
    return proc

assert run("formal-commit", ["git", "rev-parse", "HEAD"]).stdout.decode().strip() == pins["formal_commit"]
assert (formal / "lean-toolchain").read_text().strip() == pins["toolchain"]
assert pins["compiler_commit"] in run("compiler", ["lean", "--version"]).stdout.decode()
manifest = json.loads((formal / "lake-manifest.json").read_bytes())
packages = {v["name"]:v["rev"] for v in manifest["packages"]}
assert packages["mathlib"] == pins["mathlib_commit"]
(result / "lake-manifest.json").write_bytes((formal / "lake-manifest.json").read_bytes())
if run("cache", ["lake", "exe", "cache", "get"], required=False).returncode:
    run("cache-retry", ["lake", "exe", "cache", "get"])
actual = {}
for name, expected in packages.items():
    actual[name] = subprocess.check_output(["git", "-C", str(formal/".lake/packages"/name), "rev-parse", "HEAD"], text=True).strip()
    assert actual[name] == expected, name
(result / "actual-package-revisions.json").write_text(json.dumps(actual, sort_keys=True, indent=2) + "\n")
lean_path = run("lake-path", ["lake", "env", "printenv", "LEAN_PATH"]).stdout.decode().strip()
assert lean_path
paths = [str((formal / item).resolve()) for item in lean_path.split(os.pathsep) if item]
settings = {"vars":{"LEAN_PATH":os.pathsep.join([str(formal), *paths])}}
(root / "support").mkdir(exist_ok=True)
(root / "support/runtime.json").write_text(json.dumps(settings) + "\n")
