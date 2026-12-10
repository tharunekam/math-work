"""Replay the parallel Boolean matrix successor and an immutable Lean certificate."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--capsule", required=True, type=Path)
parser.add_argument("--wide", required=True, type=Path)
parser.add_argument("--literal", required=True, type=Path)
args = parser.parse_args()
for key in ["capsule", "wide", "literal"]:
    setattr(args, key, getattr(args, key).resolve())
raw = args.capsule.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
capsule = json.loads(raw)
sources = Path("composition-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    data = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(data).hexdigest() == entry["sha256"]
    (sources / name).write_bytes(data)
sys.path.insert(0, str(sources))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
for module in ["Normal35", "PositiveCases"]:
    rec = json.loads((Path("base-oleans") / (module + ".json")).read_text())
    assert rec["status"] == "VERIFIED"
    assert rec["source_sha256"] == capsule["files"][module + ".lean"]["sha256"]
    assert rec["formal"] == pinned_programs.FORMAL
    assert rec["mathlib"] == pinned_programs.MATHLIB
    assert rec["lean"].startswith("Lean (version 4.33.1,")
    assert pinned_programs.sha(Path("base-oleans") / (module + ".stdout")) == rec["stdout_sha256"]
    for name, digest in rec["objects"].items():
        assert Path(name).name == name
        obj = Path("base-oleans") / name
        assert pinned_programs.sha(obj) == digest
        shutil.copy2(obj, name)
sys.path.insert(0, str(args.wide))
from patch_wide import patch, fixture
classifier = (sources / "ClassifierSym.lean").read_text()
helper = (args.wide / "Wide35.part").read_text()
patched = patch(classifier, classifier, helper)
patched += "\n#print axioms Cage70.Checker.Wide35.step_sound\n"
(results / "ClassifierWideSym.lean").write_text(patched)
(results / "BenchmarkWide.lean").write_text(fixture(args.literal.read_text()))
timings = {}
for module in ["ClassifierWideSym", "BenchmarkWide"]:
    source = results / (module + ".lean")
    start = time.monotonic()
    try:
        pinned_programs.compile_module(module, source, results, timeout=600)
    finally:
        timings[module] = time.monotonic() - start
        for suffix in [".json", ".stdout"]:
            output = results / (module + suffix)
            if output.exists():
                print(json.dumps({"name": output.name, "content": output.read_text()}), flush=True)
receipt = {"session_id": "sess-20261210-0059-a615", "worker_commit": os.getenv("GITHUB_SHA"),
           "status": "KERNEL_VERIFIED_WIDE_SUCCESSOR_AND_LITERAL_SUBTREE", "version": version,
           "scope": "A generic successor soundness theorem, the full semantic checker, and one literal certificate replay. No whole mask is claimed.",
           "mask": 4459, "subtree": 7521, "nodes": 255, "timings": timings,
           "original_classifier_sha256": pinned_programs.sha(sources / "ClassifierSym.lean"),
           "original_fixture_sha256": pinned_programs.sha(args.literal),
           "helper_sha256": pinned_programs.sha(args.wide / "Wide35.part")}
(results / "wide-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
