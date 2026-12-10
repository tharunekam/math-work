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
parser.add_argument("--checked-helper", required=True, type=Path)
parser.add_argument("--encoding-helper", required=True, type=Path)
parser.add_argument("--mixed-dir", required=True, type=Path)
args = parser.parse_args()
for key in ["capsule", "checked_helper", "encoding_helper", "mixed_dir"]:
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
               "TailCatalogue", "PackedCert", "AllProgramCore"]:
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
for module, source in [("ClassifierChecked", args.checked_helper),
                       ("CertificateEncoding", args.encoding_helper)]:
    pinned_programs.compile_module(module, source, results, timeout=180)
    shutil.copy2(source, results / (module + ".lean"))
fixture = json.loads((args.mixed_dir / "fixture.json").read_text())
assert fixture["trace"]["nodes"] == 69995 and fixture["trace"]["models"] == 8
assert fixture["leaf"]["nodes"] == 201 and fixture["leaf"]["models"] == 1
source = (args.mixed_dir / "MixedPositive.lean").read_text()
assert fixture["leaf"]["source_state"] in source
assert "Program.build allModelAt 71" in source
for module in ["ClassifierMixedData", "MixedPositive"]:
    path = args.mixed_dir / (module + ".lean")
    shutil.copy2(path, results / path.name)
    try:
        pinned_programs.compile_module(module, path, results, timeout=900)
    finally:
        for suffix in [".json", ".stdout"]:
            output = results / (module + suffix)
            if output.exists():
                print(json.dumps({"name": output.name, "content": output.read_text()}), flush=True)
receipt = {"session_id": "sess-20261210-0059-a615", "worker_commit": os.getenv("GITHUB_SHA"),
           "status": "KERNEL_VERIFIED_MIXED_SUBTREE", "version": version,
           "scope": "201 nodes, including one actual model leaf from mask 4458. Native output is only a pair of lists of Nat. The full semantic checker verifies the decoded witness and every negative leaf in Lean's kernel.",
           "fixture": fixture}
(results / "mixed-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
