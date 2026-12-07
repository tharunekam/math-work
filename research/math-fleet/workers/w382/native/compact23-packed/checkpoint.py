"""Preserve exact certificate inputs, generators, and accepted kernel receipts."""

from pathlib import Path
import gzip
import hashlib
import io
import json
import shutil
import tarfile


root = Path(__file__).resolve().parent.parent
work = root / "compact23-packed"
stage = root / "compact-checkpoint"
prefix = stage / "research/math-fleet/workers/w382"
native = prefix / "native/compact23-packed"
strict = prefix / "checker/compact23-packed/strict"
native.mkdir(parents=True, exist_ok=True)
strict.mkdir(parents=True, exist_ok=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


members = {name: (work / name).read_bytes() for name in ["cases.json", "numeric.json"]}
for path in sorted((root / "build").glob("NumericPhysicalPart*.lean")):
    members["lean/" + path.name] = path.read_bytes()
members["lean/NumericPhysicalData.lean"] = (root / "build/NumericPhysicalData.lean").read_bytes()
buffer = io.BytesIO()
with tarfile.open(fileobj=buffer, mode="w") as archive:
    for name, data in sorted(members.items()):
        info = tarfile.TarInfo(name)
        info.size = len(data)
        info.mode = 0o644
        info.mtime = 0
        archive.addfile(info, io.BytesIO(data))
packed = gzip.compress(buffer.getvalue(), compresslevel=9, mtime=0)
archive_path = work / "numeric-certificate-data.tar.gz"
archive_path.write_bytes(packed)
with tarfile.open(archive_path, "r:gz") as archive:
    assert {item.name: archive.extractfile(item).read() for item in archive.getmembers()} == members

manifest = {
    "archive": "numeric-certificate-data.tar.gz",
    "archive_sha256": sha(packed),
    "archive_bytes": len(packed),
    "members": [{"path": name, "sha256": sha(data), "bytes": len(data)} for name, data in sorted(members.items())],
    "encoding_verification": "Every decoded tree exactly reproduces its original native certificate; every leaf partition sums to 45.",
    "kernel_scope": "Generic numeric soundness and catalogue transfer are accepted. All 61 concrete case chunks remain subject to their individual kernel receipts.",
    "accepted_catalogue_archive_sha256": "15e15370624fdc4752ffacdc55fb3aeac2d9790a22c5ee7eee709acd32a26c84",
}
(native / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
for name in ["pack.py", "check_encoding.py", "numeric.py", "generate.py", "checkpoint.py", "packing.json", "encoding.json", "numeric-check.json", "generated.json", "reproduce.log"]:
    shutil.copyfile(work / name, native / name)

modules = ["NumericPhysicalDecision", "NumericPhysicalCatalogue", "PackedPhysicalCatalogue", "PackedPhysicalSamples"]
accepted = []
for name in modules:
    base = root / "balanced/strict"
    receipt = json.loads((base / (name + ".json")).read_bytes())
    source = (base / (name + ".lean")).read_bytes()
    obj = (base / (name + ".olean")).read_bytes()
    assert receipt["accepted"] and receipt["exit_status"] == 0
    assert sha(source) == receipt["source_sha256"]
    assert len(obj) == receipt["olean_bytes"] and sha(obj) == receipt["olean_sha256"]
    assert (base / (name + ".log")).read_text() == receipt["stdout"]
    for extension in ["lean", "json", "log"]:
        shutil.copyfile(base / (name + "." + extension), strict / (name + "." + extension))
    accepted.append({"module": name, "source_sha256": sha(source), "olean_sha256": sha(obj), "audited_exports": len(receipt["axiom_audits"])})
(strict / "accepted.json").write_text(json.dumps(accepted, indent=2) + "\n")
failed = root / "balanced/strict/packed-catalogue-first-attempt"
if failed.is_dir():
    target = strict / "first-rejected-catalogue-attempt"
    target.mkdir(exist_ok=True)
    for path in failed.iterdir():
        if path.suffix in {".lean", ".json", ".log"}:
            shutil.copyfile(path, target / path.name)

parts = root / "joint-shards/full"
target = prefix / "census/opposed20/shards/checker"
target.mkdir(parents=True, exist_ok=True)
for path in sorted(parts.glob("part-*-0-4194304.json")):
    data = json.loads(path.read_text())
    assert data["exit_status"] == 0
    shutil.copyfile(path, target / path.name)

notes = prefix / "notes/2026-12-07-numeric-physical-certificates.md"
notes.parent.mkdir(exist_ok=True)
notes.write_text("""# Numeric physical certificates

The ordinary Lean 4.33.1 kernel has accepted both numeric soundness exports and both numeric catalogue-transfer exports. Each receipt records the exact source, object, command, version, stdout and approved axiom list. The earlier catalogue elaboration failure is retained with its rejected receipt.

The input contains 2,894 decision trees with 99,578 nodes and 51,236 leaves. The 2,892 cases with a 23-point left half have been reordered to the exact previously accepted catalogue. The remaining two cases have 24-point left halves and are retained in the original numeric data.

The numeric representation uses a shared dictionary of 1,321 interval partitions, eleven-bit leaf indices, seven-bit split headers and a final one-bit sentinel. Independent Python decoding reproduces every original tree exactly. Each leaf partition has total width 45. Numeric data allows the concrete certificates to satisfy the upstream gate's prohibition on string literals.

The generated case checks comprise 61 chunks. Their acceptance depends on genuine completed Lean receipts. Generic soundness alone leaves the concrete calculation open. The current globally verified finite interval bound is 40 through 42.

All available full 21-versus-20 shard receipts are copied byte for byte. Their 64-bit fingerprints retain their original integer spelling.
""")
print(json.dumps({"archive": str(archive_path), "sha256": sha(packed), "bytes": len(packed), "members": len(members), "accepted_modules": accepted, "stage": str(stage)}), flush=True)
