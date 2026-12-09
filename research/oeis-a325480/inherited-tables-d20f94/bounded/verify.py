"""Regenerate and replay a bounded presentation of the inherited A325480 authenticator."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("cofactor_archive", type=Path)
parser.add_argument("word_archive", type=Path)
parser.add_argument("work", type=Path)
parser.add_argument("--generate-only", action="store_true")
args = parser.parse_args()
manifest = json.loads((HERE.parent / "verification.json").read_text())
expected = json.loads((HERE / "bounded-plan.json").read_text())
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=True)
if any(work.iterdir()):
    raise SystemExit("Choose an empty work directory")
digest = lambda data: hashlib.sha256(data).hexdigest()
for path, key in [(args.cofactor_archive, "cofactor_archive"), (args.word_archive, "word_archive")]:
    if digest(path.read_bytes()) != manifest[key]["sha256"]:
        raise SystemExit("Original archive hash mismatch: " + key)

# Only the seven named, individually authenticated Lean sources are extracted.
names = {r["name"]: r["source_sha256"] for r in manifest["core_modules"]}
original = "Owner36InheritedAuthenticator"
names[original] = expected["source_sha256"]
inputs = work / "original"
inputs.mkdir()
with tarfile.open(args.cofactor_archive, "r:gz") as cofactor, tarfile.open(args.word_archive, "r:gz") as words:
    for name, sha in names.items():
        packet = words if name == original else cofactor
        data = packet.extractfile(name + ".lean").read()
        if digest(data) != sha:
            raise SystemExit("Archive source hash mismatch: " + name)
        (inputs / (name + ".lean")).write_bytes(data)
generated = work / "generated"
subprocess.run([sys.executable, str(HERE / "split_authenticator.py"), str(inputs / (original + ".lean")),
                str(generated)], check=True)
if json.loads((generated / "split-plan.json").read_text()) != expected:
    raise SystemExit("Different generated module order, original spans, or source hashes")
sources = generated / "split-sources"
for name, sha in expected["generated_sha256"].items():
    if digest((sources / (name + ".lean")).read_bytes()) != sha:
        raise SystemExit("Generated source hash mismatch: " + name)
print(f"Verified {len(expected['module_order'])} bounded source modules against the frozen manifest", flush=True)
if args.generate_only:
    raise SystemExit(0)
core = list(names)[:-1]
for name in core:
    shutil.copyfile(inputs / (name + ".lean"), sources / (name + ".lean"))
subprocess.run([sys.executable, str(HERE / "replay_modules.py"), str(sources),
                str(work / "objects"), *core, *expected["module_order"]], check=True)
