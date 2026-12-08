"""Check the selected two-rotation graph packets with the unchanged W402 module verifier."""
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

root = Path.cwd()
work = Path(__file__).resolve().parent.parent
diagnostics = work / "diagnostics"
stage = root / "paired-stage"
result = root / "result"
kernel = result / "kernel"
formal = root / "formal"
spec_path = stage / "local-balls/kernel-inputs.json"
all_specs = result / "manifest.json"
pins = json.loads((work / "checker/inputs.json").read_bytes())
contract = json.loads((work / "rotation-images/bench-input.json").read_bytes())
result.mkdir(exist_ok=True)
kernel.mkdir(exist_ok=True)


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()


def setup():
    loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
    if git(root / "native-loader", "hash-object", str(loader)) != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("unexpected toolchain bootstrap")
    if git(formal, "rev-parse", "HEAD") != pins["formal"]:
        raise ValueError("unexpected formal-conjectures revision")
    api = runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean = api["toolchain"]()
    lake = lean.parent / "lake.exe"
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if pins["kernel"] not in version:
        raise ValueError("unexpected Lean revision")
    with (result / "cache.log").open("wb") as log:
        subprocess.run([lake, "exe", "cache", "get"], cwd=formal, stdout=log, stderr=subprocess.STDOUT, check=True)
    if git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD") != pins["mathlib"]:
        raise ValueError("unexpected Mathlib revision")
    module_path = diagnostics / "stage_accelerated.py"
    if git(root / "harness", "hash-object", str(module_path)) != contract["stager_blob"]:
        raise ValueError("unexpected packet staging code")
    spec = importlib.util.spec_from_file_location("packet_stage", module_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    source = work / contract["path"]
    if sha256(source.read_bytes()).hexdigest() != contract["source_sha256"]:
        raise ValueError("unexpected full graph proof")
    module.CANDIDATE_SHA = contract["source_sha256"]
    module.stage(source, diagnostics / "verify-original.py", stage, contract["orders"], contract["timeout_seconds"])
    all_specs.write_bytes(spec_path.read_bytes())
    (result / "paired-provenance.json").write_bytes((stage / "provenance.json").read_bytes())
    toolchain = {"version": version, "lean": str(lean), "lake": str(lake), "worker": os.environ["GITHUB_SHA"],
                 "formal": pins["formal"], "mathlib": pins["mathlib"], "source_sha256": contract["source_sha256"]}
    (result / "toolchain.json").write_text(json.dumps(toolchain, indent=2) + "\n")


def native(names):
    specs = json.loads(all_specs.read_bytes())
    tools = json.loads((result / "toolchain.json").read_bytes())
    os.environ["PATH"] = str(Path(tools["lean"]).parent) + os.pathsep + os.environ["PATH"]
    for name in names:
        for previous in specs[name]["imports"]:
            evidence = json.loads((kernel / (previous + ".json")).read_bytes())
            if not evidence["passed"]:
                raise ValueError("a required kernel module did not pass")
    spec_path.write_text(json.dumps({key: specs[key] for key in names}, indent=2) + "\n")
    proc = subprocess.run([tools["lake"], "env", sys.executable, str(stage / "local-balls/verify_modules.py"),
                           tools["lean"], str(kernel)], cwd=formal)
    for name in names:
        record = kernel / (name + ".json")
        if record.exists():
            print(record.read_text(encoding="utf-8"), flush=True)
            if not json.loads(record.read_bytes())["passed"]:
                for suffix in (".stdout", ".stderr"):
                    print((kernel / (name + suffix)).read_text(encoding="utf-8", errors="replace"), flush=True)
    proc.check_returncode()


mode = sys.argv[1]
if mode == "setup":
    setup()
elif mode == "helpers":
    native(["PackedHelpers"])
elif mode == "small":
    native([f"P{order:02}" for order in contract["orders"] if order < max(contract["orders"])])
elif mode == "largest":
    native([f"P{max(contract['orders']):02}"])
else:
    raise ValueError("unknown finite-order check")
