"""Quote pure generated certificate data, then verify it independently in Lean's kernel."""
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
parser.add_argument("--stream", required=True, type=Path)
parser.add_argument("--compact", required=True, type=Path)
parser.add_argument("--mixed", required=True, type=Path)
parser.add_argument("--baseline", required=True, type=Path)
args = parser.parse_args()
for key in ["capsule", "stream", "compact", "mixed", "baseline"]:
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
for module in ["Normal35", "PositiveCases", "ClassifierSym", "MaskSeed",
               "TailCatalogue", "PackedCert"]:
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
sys.path.insert(0, str(args.compact))
from stream_emit import full_candidate
baseline = args.baseline.read_bytes()
assert hashlib.sha256(baseline).hexdigest() == "75adc6b2d8c2d28429b85fd24399e247732c910dacf1b9bf474ed2077598fe15"
witness = (args.compact / "CompactWitness.part").read_text()
stream = (args.compact / "ClassifierStream.part").read_text()
mixed = (args.mixed / "ClassifierMixedData.lean").read_text()
candidate = full_candidate(baseline.decode(), witness, mixed, stream)
assert len(candidate.encode()) <= 512 * 1024
assert candidate.count("eval% (Program.streamFromSeed ") == 22
assert candidate.count("theorem programMask") == 22
assert candidate.count("theorem OMA.solution :") == 1
(results / "CandidateStream.lean").write_text(candidate)
core_body = candidate.split("namespace Cage70.Checker.Composition", 1)[1].split(
    "open _root_.Cage70.Checker.Composition", 1)[0]
core = ("import MaskSeed\nimport TailCatalogue\nimport PackedCert\nimport Mathlib.Tactic.Eval\n\n"
        "namespace Cage70.Checker.Composition" + core_body + "\nend Cage70.Checker\n")
assert core.count("unpackSmallModel 0x") == 632
(results / "CompactStreamCore.lean").write_text(core)
shutil.copy2(args.stream / "StreamPositive.lean", results / "StreamPositive.lean")
for module in ["CompactStreamCore", "StreamPositive"]:
    source = results / (module + ".lean")
    try:
        pinned_programs.compile_module(module, source, results, timeout=900)
    finally:
        for suffix in [".json", ".stdout"]:
            output = results / (module + suffix)
            if output.exists():
                print(json.dumps({"name": output.name, "content": output.read_text()}), flush=True)
receipt = {"session_id": "sess-20261210-0059-a615", "worker_commit": os.getenv("GITHUB_SHA"),
           "status": "KERNEL_VERIFIED_STREAMING_SUBTREE", "version": version,
           "scope": "The exact producer and all 632 compact entries compile. A 191-node subtree has one model and an independent kernel check. The 32769-token boundary probe verifies the packed block count and trailing word. The entire candidate is emitted, not claimed verified.",
           "source_bytes": len(candidate.encode()), "candidate_sha256": hashlib.sha256(candidate.encode()).hexdigest(),
           "fixture": json.loads((args.stream / "fixture.json").read_text())}
(results / "stream-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
