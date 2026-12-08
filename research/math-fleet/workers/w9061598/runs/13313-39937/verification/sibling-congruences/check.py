"""Audit exact independent E1052 and A154258 Lean modules on one pinned native toolchain."""
from hashlib import sha256
from pathlib import Path
import json
import os
import runpy
import shutil
import subprocess
import time

root = Path.cwd()
formal, proofs, result = (root / n for n in ("formal", "proofs", "result"))
result.mkdir(exist_ok=True)
spec = json.loads(Path(__file__).with_name("inputs.json").read_bytes())
obj = formal / ".lake/build/lib/lean"

def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

def save(name, data):
    (result / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

assert git(formal, "rev-parse", "HEAD") == spec["formal"]
for mod, entry in spec["modules"].items():
    checkout = root / entry["checkout"]
    file = checkout / entry["path"]
    assert git(checkout, "rev-parse", "HEAD") == entry["ref"]
    assert git(checkout, "hash-object", str(file)) == entry["blob"]
    shutil.copyfile(file, formal / file.name)

loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
assert git(root / "native-loader", "hash-object", str(loader)) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
api = runpy.run_path(str(loader))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
lake = lean.parent / "lake.exe"
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
with (result / "cache.log").open("wb") as stream:
    subprocess.run([lake, "exe", "cache", "get"], cwd=formal, stdout=stream, stderr=subprocess.STDOUT, check=True)
packages = {p["name"]: p["rev"] for p in json.loads((formal / "lake-manifest.json").read_bytes())["packages"] if p["type"] == "git"}
for name, sha in packages.items():
    assert git(formal / ".lake/packages" / name, "rev-parse", "HEAD") == sha
assert packages["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
save("platform.json", {"lean": version, "formal": spec["formal"], "mathlib": packages["mathlib"], "packages": packages, "sources": spec["modules"], "run": os.environ["GITHUB_RUN_ID"]})
print(version, flush=True)
obj.mkdir(parents=True, exist_ok=True)

def check(source, command, label):
    before = time.monotonic()
    proc = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=4800)
    out = proc.stdout.decode("utf-8", errors="replace")
    save(label + ".json", {"file": source.name, "sha256": sha256(source.read_bytes()).hexdigest(), "argv": list(map(str,command)),
         "cwd": str(formal), "exit": proc.returncode, "stdout_and_stderr": out, "seconds": time.monotonic()-before})
    print(label, "exit", proc.returncode, out, flush=True)
    if proc.returncode: raise RuntimeError(label)
    return out

def chain(names):
    for mod in names:
        file = formal / (mod + ".lean")
        ole = obj / (mod + ".olean")
        base = [str(lake), "env", "lean", "-DwarningAsError=true"]
        check(file, base + ["-o", str(ole), file.name], mod)
        assert ole.is_file()
        audit = formal / (mod + "AxiomAudit.lean")
        decls = spec["modules"][mod]["audit"]
        audit.write_text("import " + mod + "\n" + "".join("#print axioms " + n + "\n" for n in decls), encoding="utf-8")
        out = check(audit, base + [audit.name], mod + "-audit")
        save(mod + "-trusted.json", {n: api["axioms"](out, n) for n in decls})

failures = []
for mod in spec["modules"]:
    try:
        chain([mod])
    except (RuntimeError, subprocess.SubprocessError) as exc:
        print(f"{mod}: {exc}", flush=True)
        failures.append(mod)
save("receipt.json", {"modules": spec["modules"], "lean": version, "failed": failures,
     "exit": int(bool(failures)), "github_run": os.environ["GITHUB_RUN_ID"]})
raise SystemExit(int(bool(failures)))
