"""Run under the pinned project's lake env. Check and resume generated modules using stock Lean."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("sources", type=Path, help="directory produced by generate-strip.py")
parser.add_argument("build", type=Path, help="local artifacts, module logs, and verification receipts")
parser.add_argument("--pratt", type=Path, required=True)
parser.add_argument("--core", type=Path, default=Path(__file__).with_name("SquareCertificate.lean"))
parser.add_argument("--lean", default="lean")
parser.add_argument("--adjacent-core", type=Path, default=Path(__file__).with_name("AdjacentCertificate.lean"))
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--mathlib", type=Path, help="pinned Mathlib checkout for the revision receipt")
args = parser.parse_args()
assert args.jobs > 0
src, build = args.sources.resolve(), args.build.resolve()
build.mkdir(parents=True, exist_ok=True)
prereqs = build / "prerequisites"
prereqs.mkdir(exist_ok=True)
manifest = json.loads((src / "manifest.json").read_text())
prelude = [("PrattCore", args.pratt, []), ("SquareCertificate", args.core, ["PrattCore"])]
if manifest.get("adjacent"):
    prelude.append(("AdjacentCertificate", args.adjacent_core, ["SquareCertificate"]))
for name, path, _ in prelude:
    target = prereqs / (name + ".lean")
    if target.resolve() != path.resolve():
        shutil.copyfile(path, target)
env = os.environ.copy()
inherited = env.get("LEAN_PATH", "")
env["LEAN_PATH"] = str(build) + (os.pathsep + inherited if inherited else "")
lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
version = subprocess.check_output([lean, "--version"], text=True, env=env).strip()
revision = None if args.mathlib is None else subprocess.check_output(
    ["git", "-C", str(args.mathlib), "rev-parse", "HEAD"], text=True).strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def save_json(path, value):
    temp = path.with_suffix(".pending")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temp, path)

modules = {}
for name, _, dependencies in prelude:
    file = prereqs / (name + ".lean")
    modules[name] = (file, digest(file), dependencies)
for name in manifest["order"]:
    row = manifest["modules"][name]
    file = src / (name + ".lean")
    assert digest(file) == row["sha256"], file
    modules[name] = (file, row["sha256"], row["imports"])
done = {}
def check_one(name):
    source, source_hash, imports = modules[name]
    artefact = build / (name + ".olean")
    record_file = build / (name + ".json")
    log = build / (name + ".log")
    deps = {dep:done[dep]["olean_sha256"] for dep in imports}
    inputs = dict(lean_version=version, mathlib_commit=revision,
                  source_sha256=source_hash, prerequisite_sha256=deps)
    if record_file.exists() and artefact.is_file() and log.is_file():
        previous = json.loads(record_file.read_text())
        if (previous["inputs"] == inputs and previous["accepted"] and
            digest(artefact) == previous["olean_sha256"] and digest(log) == previous["log_sha256"]):
            return previous
    command = [lean, "-o", str(artefact), source.name]
    started = time.time()
    with log.open("wb") as stdout:
        result = subprocess.run(command, cwd=source.parent, stdout=stdout, stderr=subprocess.STDOUT, env=env)
    output = log.read_text(errors="replace")
    axioms = set()
    for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", output):
        axioms.update(item.strip() for item in group.split(",") if item.strip())
    warnings = bool(re.search(r":\d+:\d+: warning:", output))
    accepted = result.returncode == 0 and not warnings and axioms <= {"propext", "Classical.choice", "Quot.sound"}
    receipt = dict(name=name, inputs=inputs, command=command, cwd=str(source.parent),
                 started_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(started)),
                 elapsed_seconds=round(time.time()-started,3), exit_status=result.returncode,
                 warnings=warnings, printed_axioms=sorted(axioms), accepted=accepted,
                 log_sha256=digest(log), olean_sha256=digest(artefact) if accepted else None)
    save_json(record_file, receipt)
    if not accepted:
        raise RuntimeError(f"{name} failed; read {log}\n" + output[-1700:])
    return receipt

t0 = time.time()
pending = list(modules)
running = {}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or running:
        ready = [name for name in pending if all(d in done for d in modules[name][2])]
        for name in ready[:args.jobs-len(running)]:
            pending.remove(name)
            running[pool.submit(check_one, name)] = name
        if not running:
            raise RuntimeError("No ready module; check the manifest for a missing import or cycle.")
        finished, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
        for future in finished:
            name = running.pop(future)
            done[name] = future.result()
            print(f"{len(done)}/{len(modules)} {name} {done[name]['elapsed_seconds']}s", flush=True)
target = manifest.get("target", "SquareStrip")
assert target in done
result = dict(lean_version=version, mathlib_commit=revision, root_lower=manifest["start"],
              root_upper_exclusive=manifest["stop"], prime_roots=manifest["root_count"],
              prime_nodes=manifest["lucas_nodes"], modules=len(done), elapsed_seconds=round(time.time()-t0,3),
              source_manifest_sha256=digest(src / "manifest.json"), final=done[target])
save_json(build / "strip-receipt.json", result)
print(json.dumps(result, sort_keys=True))
