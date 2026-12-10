"""Validate exact packed row-union identities and representative geometric leaves."""
import argparse, base64, gzip, hashlib, json, os, shutil, sys, time
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for flag in ("capsule", "geometry", "lemmas"):
    parser.add_argument("--" + flag, type=Path, required=True)
args = parser.parse_args()
for flag in vars(args):
    setattr(args, flag, getattr(args, flag).resolve())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")
def report(data):
    print(json.dumps(data), flush=True)

assert sha(args.capsule) == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
capsule = json.loads(args.capsule.read_text())
sources = Path("mask-inputs").resolve()
sources.mkdir(exist_ok=True)
for name, entry in capsule["files"].items():
    assert Path(name).name == name
    data = gzip.decompress(base64.b64decode(entry["gzip_base64"], validate=True))
    assert hashlib.sha256(data).hexdigest() == entry["sha256"]
    (sources / name).write_bytes(data)
sys.path.insert(0, str(sources))
import pinned_programs
version = pinned_programs.verify_environment()
out = Path("results").resolve()
out.mkdir(exist_ok=True)
reused = {}
for directory, modules in [
    (Path("base-oleans"), ["Normal35", "PositiveCases", "ClassifierSym"]),
    (Path("hall-oleans"), ["ClassifierHallGeometry", "ClassifierHall"]),
]:
    for module in modules:
        row = json.loads((directory / (module + ".json")).read_text())
        expected = (capsule["files"][module + ".lean"]["sha256"] if directory.name == "base-oleans"
                    else sha(args.lemmas / (module + ".lean")))
        assert row["status"] == "VERIFIED" and row["source_sha256"] == expected
        assert row["formal"] == pinned_programs.FORMAL and row["mathlib"] == pinned_programs.MATHLIB
        assert row["lean"].startswith("Lean (version 4.33.1,")
        assert sha(directory / (module + ".stdout")) == row["stdout_sha256"]
        assert all(set(ax) <= pinned_programs.SAFE for ax in row["axioms"].values())
        assert module + ".olean" in row["objects"]
        for name, digest in row["objects"].items():
            assert Path(name).name == name and sha(directory / name) == digest
            shutil.copy2(directory / name, name)
        reused[module] = row
save(out / "reused.json", reused)
timings = {}
for module in ["ClassifierFastGeometry", "FastGeometryPilot"]:
    source = args.geometry / (module + ".lean")
    shutil.copy2(source, out / source.name)
    start = time.monotonic()
    try:
        pinned_programs.compile_module(module, source, out, timeout=600)
    finally:
        timings[module] = time.monotonic() - start
        for suffix in [".json", ".stdout"]:
            result = out / (module + suffix)
            if result.exists():
                report({"name": result.name, "content": result.read_text()})
data = {"session_id": "sess-20261210-0059-a615", "worker_commit": os.getenv("GITHUB_SHA"),
        "status": "KERNEL_VERIFIED_GEOMETRY_EQUIVALENCE", "version": version,
        "timings": timings, "trace_sha256": "d3ab86e302cd82d20e1542b9ae0f56891c8358bec2bcfdf1abaeecea843efd8f",
        "mask": 4732, "finite_offsets": [21, 22, 23, 24, 66, 75, 78, 84, 25, 6917, 9192, 9958, 32, 7315, 8427, 9365],
        "scope": "Generic equality to the original Hall checker on arbitrary trees and states, plus 16 geometric examples. The side's unused forbidden mask is zeroed for each example. This is not an assembly of an entire mask."}
save(out / "fast-geometry-receipt.json", data)
report(data)
