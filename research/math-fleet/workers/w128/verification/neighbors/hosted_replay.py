"""Continue the pinned extremizer classification immediately with both neighboring-window bounds."""
import argparse
import base64
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile

expected = {
    "compressed": "90b25dd752ffa1506d10caf926a362aeaed8b9b66cf17b6fd4a39a8b4817f488",
    "WindowBound90.lean": "8c88b296dc381b26687ec83e81caf47ce06654141e2c5215c9620b3a3b4bbfd1",
}
sources = {
    "README.md", "NeighborPacking.lean", "NeighborGlobal.lean",
    "BoundaryFromClassification.lean", "Neighbor49AfterClassification.lean",
    "Neighbor48AfterClassification.lean", "NeighborVerified49.lean", "NeighborVerified48.lean",
    "check_witnesses.py", "packing.py", "emit_packing.py", "run_checks.py",
    "packing-32.json", "packing-26.json", "witness-audit.json",
}
axioms = {"propext", "Classical.choice", "Quot.sound"}
parser = argparse.ArgumentParser()
parser.add_argument("--worker", type=Path, required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--prerequisites", type=Path, required=True)
parser.add_argument("--lean", type=Path, required=True)
parser.add_argument("--plan", action="store_true")
args = parser.parse_args()
worker = args.worker.resolve()
output = args.output.resolve()
output.mkdir(parents=True, exist_ok=True)
bundle = worker / "verification/neighbors/neighbors-source.tar.gz.b64"
compressed = base64.b64decode(b"".join(bundle.read_bytes().split()), validate=True)
assert sha256(compressed).hexdigest() == expected["compressed"]
with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as archive:
    members = archive.getmembers()
    assert len(members) == len(sources) and {m.name for m in members} == sources
    for item in members:
        assert item.isfile() and item.size < 200000
        (output / item.name).write_bytes(archive.extractfile(item).read())
window = worker / "WindowBound90.lean"
assert sha256(window.read_bytes()).hexdigest() == expected[window.name]
(output / window.name).write_bytes(window.read_bytes())
python = sys.executable
result = subprocess.check_output([python,"check_witnesses.py"], cwd=output)
assert json.loads(result) == json.loads((output / "witness-audit.json").read_text())
subprocess.run([python,"emit_packing.py"], cwd=output, check=True)
assert len(list(output.glob("Adjacent*Chunk*.lean"))) == 21
if args.plan:
    print("15 archived inputs, both integer witness tables, 21 regenerated Lean parts and the pinned window source verified")
    sys.exit(0)
lean = args.lean.resolve()
version = subprocess.check_output([lean,"--version"], text=True).strip()
assert "version 4.33.1," in version and "819816b2" in version
extrema = worker / "extrema"
directories = [output, extrema, extrema/"check26", extrema/"check32", args.prerequisites.resolve()]
env = dict(os.environ, LEAN=str(lean), PACKING_JOBS="2", LEAN_PATH=os.pathsep.join(map(str,directories)))
classification = {}
for width in [26,32]:
    sub = extrema/f"check{width}"
    data = json.loads((sub/"receipt.json").read_text())
    assert data["width"] == width and data["count"] == {26:80,32:121}[width]
    assert set(data["axioms"]) <= axioms
    for rel, digest in data["sha256"].items():
        assert sha256((extrema/rel).read_bytes()).hexdigest() == digest
    assert (sub/f"Classify{width}.olean").stat().st_size > 255
    classification[width] = sha256((sub/"receipt.json").read_bytes()).hexdigest()
def compile_one(name):
    log = output/(name+".log")
    with log.open("w") as out:
        subprocess.run([lean,"-j1","-M","2000","-o",name+".olean",name+".lean"],
                       cwd=output,env=env,stdout=out,stderr=subprocess.STDOUT,check=True)
    assert (output/(name+".olean")).stat().st_size > 255
for name in ["WindowBound90","NeighborPacking","NeighborGlobal","BoundaryFromClassification"]:
    compile_one(name)
subprocess.run([python,"run_checks.py"],cwd=output,env=env,check=True)
for name in ["Neighbor49AfterClassification","Neighbor48AfterClassification","NeighborVerified49","NeighborVerified48"]:
    compile_one(name)
audits = {}
for bound in [49,48]:
    name = f"FourTermInterval.NeighborPacking.upper90_le{bound}"
    log = (output/f"NeighborVerified{bound}.log").read_text()
    res = re.fullmatch(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^]]*)\]\s*",log)
    assert res and set(res[1].split(", ")) <= axioms
    audits[name] = res[1].split(", ")
receipt = {
    "scope": "Unconditional 90-position interval cardinality upper bounds for four-term-progression-free Boolean selectors. The registered target is 40.",
    "lean": version, "classification_receipt_sha256": classification,
    "source_archive_sha256": expected["compressed"], "verified_neighbor_masks": 201,
    "orientations": 2, "joined_chunk_count": 21, "theorems": audits,
    "source_sha256": {p.name:sha256(p.read_bytes()).hexdigest() for p in sorted(output.glob("*.lean"))},
}
(output/"neighbor-verified.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(audits,indent=2))
