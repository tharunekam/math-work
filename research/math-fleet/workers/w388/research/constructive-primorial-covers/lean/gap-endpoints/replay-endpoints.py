"""Regenerate and check both endpoints of the concrete 760696-wide gap using Lean 4.33.1."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

here = Path(__file__).resolve().parent
lean_sources = here.parent
bitmap = lean_sources / "bit-cover"
sliced = bitmap / "sliced"

def digest(raw):
    return sha256(raw).hexdigest()

def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", required=True, type=Path)
parser.add_argument("--work", type=Path, help="Parent directory for the fresh isolated build")
args = parser.parse_args()
lean = args.lean.resolve()
work = Path(tempfile.mkdtemp(prefix="w388-endpoint-gap-", dir=args.work)).resolve()
print("Output directory", work, flush=True)
manifest = json.loads((here / "endpoint-proof-manifest.json").read_bytes())
version = subprocess.check_output([lean, "--version"]).decode().strip()
if "4.33.1" not in version or manifest["lean_commit"] not in version:
    raise RuntimeError(f"Unexpected Lean version: {version}")

source = lean_sources.parent / "protected-menu" / "gap-760696.json"
assert digest(source.read_bytes()) == manifest["assignment_sha256"]
unsplit = work / "interval-source.txt"
node = shutil.which("node")
if node is None:
    raise SystemExit("Node.js is required to regenerate the original interval certificate.")
subprocess.run([node, bitmap / "generate-bit.cjs", source, unsplit, "4096", "10070"], check=True)
assert digest(unsplit.read_bytes()) == manifest["unsplit_sha256"]
regen = work / "original-slices"
subprocess.run([sys.executable, sliced / "split-bitmap.py", unsplit, regen, "3"], check=True)
original = json.loads((sliced / "slices.json").read_bytes())
for name in original["order"]:
    filename = name + ".lean"
    raw = (regen / filename).read_bytes()
    assert raw == (sliced / filename).read_bytes()
    assert digest(raw) == original["sources"][filename]
    if name == "Bit10070Anchor":
        (work / filename).write_bytes(raw)

endpoints = work / "regenerated-endpoints"
subprocess.run([sys.executable, here / "generate-narrow-endpoints.py",
                sliced / "Bit10070Anchor.lean", endpoints], check=True)
names = ["EndpointAnchor", "EndpointProductNarrow",
         *(f"EndpointRow{i:03d}" for i in range(26)), "EndpointPairNarrow",
         "EndpointAnchorEquality", "EndpointPair"]
for name in names:
    filename = name + ".lean"
    raw = (endpoints / filename).read_bytes()
    assert raw == (here / "narrow" / filename).read_bytes(), name
    (work / filename).write_bytes(raw)
for path in (lean_sources / "CoverBlock.lean", bitmap / "BitCover.lean",
             here / "EndpointSieve.lean"):
    shutil.copyfile(path, work / path.name)

env = dict(os.environ)
env["LEAN_PATH"] = str(work)
env["LEAN_NUM_THREADS"] = "1"
results = []
for module in manifest["modules"]:
    name = module["name"]
    source_path = work / (name + ".lean")
    raw_source = source_path.read_bytes()
    assert digest(raw_source) == module["source_sha256"], name
    obj = work / (name + ".olean")
    cmd = [str(lean), "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
           "--root=" + str(work), "-o", str(obj), str(source_path)]
    started = time.monotonic()
    completed = subprocess.run(cmd, cwd=work, env=env, capture_output=True)
    output = completed.stdout + completed.stderr
    (work / (name + ".jsonl")).write_bytes(output)
    messages = [json.loads(line) for line in output.splitlines() if line.strip()]
    info_only = all(m.get("severity") == "information" for m in messages)
    reports = [m.get("data", "").strip() for m in messages]
    object_raw = obj.read_bytes() if obj.is_file() else b""
    passed = (completed.returncode == 0 and info_only and reports == module["axiom_reports"]
              and len(object_raw) > 64 and object_raw.startswith(b"olean"))
    row = {"name": name, "accepted": passed, "argv": cmd, "version": version,
           "exit": completed.returncode, "elapsed": round(time.monotonic()-started, 3),
           "source_sha256": digest(raw_source), "stdout_sha256": digest(output),
           "stdout": output.decode(), "object_sha256": digest(object_raw) if object_raw else None}
    save(work / (name + ".receipt.json"), row)
    print(name, completed.returncode, passed, flush=True)
    if not passed:
        raise SystemExit(f"Verification failed; see {work / (name + '.jsonl')}")
    results.append(row)
save(work / "complete-receipt.json", {"version": version, "modules": results})
print("Verified", len(results), "modules and", sum(len(m["axiom_reports"]) for m in manifest["modules"]),
      "axiom reports.", flush=True)
