"""Run the native Windows kernel on exact files from the independently reproduced 852-file tree."""
from concurrent.futures import ThreadPoolExecutor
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
spec = json.loads(Path(__file__).with_name("windows-raw-shell-inputs.json").read_bytes())
src = proofs / spec["source_directory"]
obj = formal / ".lake/build/lib/lean"

def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

def save(name, data):
    (result / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

assert git(proofs, "rev-parse", "HEAD") == spec["source"]
assert git(proofs, "rev-parse", "HEAD:" + spec["source_directory"]) == spec["tree"]
assert git(formal, "rev-parse", "HEAD") == spec["formal"]
for mod, expected in spec["modules"].items():
    file = src / (mod + ".lean")
    assert git(proofs, "hash-object", str(file)) == expected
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
save("platform.json", {"lean": version, "formal": spec["formal"], "mathlib": packages["mathlib"], "packages": packages, "source": spec["source"], "tree": spec["tree"], "run": os.environ["GITHUB_RUN_ID"]})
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
        decls = spec["audit"][mod]
        audit.write_text("import " + mod + "\n" + "".join("#print axioms " + n + "\n" for n in decls), encoding="utf-8")
        out = check(audit, base + [audit.name], mod + "-audit")
        save(mod + "-trusted.json", {n: api["axioms"](out, n) for n in decls})

chains = [["FiniteShell", "Shell16Numbers", "Shell16Row002", "Shell16Row080"], ["ElementaryEC", "ElementaryECReplay", "Shell16Prime000Checked"], ["CertifiedProthRoots"]]
with ThreadPoolExecutor(max_workers=2) as pool:
    jobs = [pool.submit(chain, path) for path in chains]
    failures = []
    for job in jobs:
        try: job.result()
        except Exception as err: failures.append(repr(err))
if failures: raise RuntimeError(str(failures))
save("pilot-receipt.json", {"checked": list(spec["modules"]), "exit": 0, "lean": version, "source": spec["source"], "tree": spec["tree"], "github_run": os.environ["GITHUB_RUN_ID"]})
