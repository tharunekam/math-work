"""Verify the generic maximal-root reduction against the original checked normal form."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

CAPSULE_SHA256 = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
PREVIOUS_RUN = 47716471019

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def restore_checked_module(directory, module, source_sha256):
    receipt = json.loads((directory / (module + ".json")).read_text())
    assert receipt["status"] == "VERIFIED", (module, receipt)
    assert receipt["source_sha256"] == source_sha256, module
    assert receipt["formal"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert receipt["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert receipt["lean"].startswith("Lean (version 4.33.1,")
    assert set().union(*(set(xs) for xs in receipt["axioms"].values())) <= {
        "propext", "Classical.choice", "Quot.sound"
    }
    assert module + ".olean" in receipt["objects"]
    for name, expected in receipt["objects"].items():
        assert Path(name).name == name
        source = directory / name
        assert digest(source) == expected, name
        shutil.copy2(source, name)
    return receipt


parser = argparse.ArgumentParser(description="Compile the E64 maximal-root helper.")
parser.add_argument("--capsule", required=True, type=Path)
parser.add_argument("--helper", required=True, type=Path)
parser.add_argument("--geometry", required=True, type=Path)
parser.add_argument("--domains", required=True, type=Path)
parser.add_argument("--petersen", required=True, type=Path)
parser.add_argument("--lift", required=True, type=Path)
parser.add_argument("--parity", required=True, type=Path)
parser.add_argument("--mates", required=True, type=Path)
parser.add_argument("--sheets", required=True, type=Path)
parser.add_argument("--chart", required=True, type=Path)
parser.add_argument("--split", required=True, type=Path)
parser.add_argument("--routes", required=True, type=Path)
args = parser.parse_args()
args.helper = args.helper.resolve()
args.geometry = args.geometry.resolve()
args.domains = args.domains.resolve()
args.petersen = args.petersen.resolve()
args.lift = args.lift.resolve()
args.parity = args.parity.resolve()
args.mates = args.mates.resolve()
args.sheets = args.sheets.resolve()
args.chart = args.chart.resolve()
args.split = args.split.resolve()
args.routes = args.routes.resolve()
assert digest(args.geometry) == "6977bdf620c727ac18221188d39fe7f05b4cae5ffa89cdf0f56ab6ed36b9e594"
assert digest(args.capsule) == CAPSULE_SHA256
capsule = json.loads(args.capsule.read_text())
sources = Path("maxroot-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    raw = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(raw).hexdigest() == entry["sha256"], name
    (sources / name).write_bytes(raw)
sys.path.insert(0, str(sources))
import pinned_programs

version = pinned_programs.verify_environment()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
(results / "version.txt").write_text(version + "\n")
(results / "capsule.sha256").write_text(CAPSULE_SHA256 + "\n")
reused = {}
for module in ["Normal35"]:
    reused[module] = restore_checked_module(
        Path("base-oleans"), module, capsule["files"][module + ".lean"]["sha256"]
    )
(results / "reused.json").write_text(json.dumps(reused, indent=2) + "\n")
targets = [
    ("ClassifierMaxRoot", args.helper),
    ("ClassifierHallGeometry", args.geometry),
    ("ClassifierDistantDomains", args.domains),
    ("ClassifierPetersen", args.petersen),
    ("ClassifierLift", args.lift),
    ("ClassifierPetersenParity", args.parity),
    ("ClassifierPetersenMates", args.mates),
    ("ClassifierPetersenSheets", args.sheets),
    ("ClassifierPetersenChart", args.chart),
    ("ClassifierPetersenSplit", args.split),
    ("ClassifierPetersenRoutes", args.routes),
    ("ClassifierPetersenGauge", args.routes.parent / "ClassifierPetersenGauge.lean"),
    ("ClassifierPetersenObstruction", args.routes.parent / "ClassifierPetersenObstruction.lean"),
    ("ClassifierPetersenCodes", args.routes.parent / "ClassifierPetersenCodes.lean"),
    ("ClassifierPetersenModels", args.routes.parent / "ClassifierPetersenModels.lean"),
    ("ClassifierPetersenClassification", args.routes.parent / "ClassifierPetersenClassification.lean"),
]
receipt = {
    "session_id": "sess-20261210-0059-a615",
    "status": "IN_PROGRESS",
    "compiler": version,
    "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "previous_run": PREVIOUS_RUN,
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "capsule_sha256": CAPSULE_SHA256,
    "source_sha256": {name: digest(path) for name, path in targets},
    "scope": "Finite selection of a globally maximal normalized root, reduction of Supports to those roots, and sound rejection by a marked larger-root witness. Also derive exact distant domains and sound symmetric pruning for any proved local filter. The conditional five-center reduction proves the partition, cross-group pairing, the two-element label fibers and the local bijection of the Petersen double cover. The sections module extracts lift coordinates and symmetric voltages. Two further modules isolate the four-pentagon parity obstruction and the eighteen possible mate-rank tuples assuming their displayed coordinate predicates. The chart covers the thirty noncentral vertices by five colors, three ranks and two sheets. Under the explicit split condition on the voltage, the split module derives the eighteen possible mate assignments. The route module proves that adjacent base edges cannot both have forced twin matches. The gauge and obstruction modules eliminate nonzero voltage classes using seven rank tests. The codebook establishes point and line injections for split coordinates. The last two modules check the eighteen model witnesses and derive Supports from one five-point distant clique in either orientation. These are helper proofs, not a completed classification.",
}
started = time.monotonic()
failures = {}
try:
    for module, source in targets:
        shutil.copy2(source, results / source.name)
        try:
            pinned_programs.compile_module(module, source, results, timeout=180)
        except Exception as exc:
            failures[module] = str(exc)
            print(str(exc), flush=True)
    receipt["status"] = "FAILED" if failures else "KERNEL_VERIFIED_HELPERS"
    if failures:
        receipt["errors"] = failures
finally:
    receipt["seconds"] = time.monotonic() - started
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

for module, _ in targets:
    for suffix in [".json", ".stdout"]:
        file = results / (module + suffix)
        if file.exists():
            print("BEGIN " + file.name, flush=True)
            print(file.read_text(), flush=True)
            print("END " + file.name, flush=True)
print("BEGIN receipt.json", flush=True)
print((results / "receipt.json").read_text(), flush=True)
print("END receipt.json", flush=True)

if failures:
    raise SystemExit(1)
