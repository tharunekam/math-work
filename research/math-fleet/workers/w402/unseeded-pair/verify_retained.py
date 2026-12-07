"""Independently reconstruct every branch from the two isolated marked vertices."""
from argparse import ArgumentParser
import base64
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("physical_replay", ROOT.parent / "sixteen-at-leaves" / "replay.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
parser = ArgumentParser()
parser.add_argument("mode", choices=("short", "full"))
parser.add_argument("--output", type=Path)
args = parser.parse_args()
metadata = json.loads((ROOT / "cpp-results.json").read_text())[args.mode]
original = base64.b64decode((ROOT / (args.mode + "-originals.zip.b64")).read_bytes().strip(), validate=True)
with zipfile.ZipFile(io.BytesIO(original)) as archive:
    assert archive.testzip() is None
    raw = archive.read("advice.raw")
    packed = archive.read("advice.bin")
    terminals = archive.read("terminals.txt")
assert hashlib.sha256(raw).hexdigest() == metadata["raw_sha256"]
assert hashlib.sha256(packed).hexdigest() == metadata["packed_sha256"]
assert hashlib.sha256(terminals).hexdigest() == metadata["witnesses_sha256"]
closures = []
for line in terminals.splitlines():
    n, *numbers = map(int, line.split())
    closures.append({"rows": numbers[:n], "ring": numbers[n:]})
lengths = (3, 7) if args.mode == "short" else (3, 7, 15)
actual = module.Replay(None, False, raw, packed, closures, path_lengths=lengths).run()
for field in ("nodes", "bits", "bytes"):
    assert metadata[field] == actual[field]
assert len(closures) == actual.get("sixteen",0) == metadata["cycles"]
if args.mode == "short":
    types = json.loads((ROOT / "terminal-types.json").read_text())
    assert len(types["assignments"]) == len(closures)
    for closure, (index, perm) in zip(closures, types["assignments"]):
        rows = closure["rows"]
        form = types["groups"][index]["rows"]
        n = len(rows)
        assert len(form) == n and sorted(perm) == list(range(n)) and set(perm[:2]) == {0,1}
        assert all(((rows[u] >> v) & 1) == ((form[perm[u]] >> perm[v]) & 1)
                   for u in range(n) for v in range(n))
report = json.dumps(actual, indent=2) + "\n"
if args.output:
    args.output.write_text(report)
print(report, end="")
