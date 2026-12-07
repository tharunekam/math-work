"""Pack the existing physical case trees with explicit interval partitions."""

from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import time


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("census", type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
source = args.census / "decision_programs.py"
specification = importlib.util.spec_from_file_location("decision_programs", source)
original = importlib.util.module_from_spec(specification)
specification.loader.exec_module(original)
inputs = args.census / "compact-dense.tsv"
rows = []
nodes = 0
leaves = 0


def pack(tree):
    global nodes, leaves
    nodes += 1
    if isinstance(tree, tuple):
        leaves += 1
        assert sum(tree) == 45 and all(1 <= width <= 23 for width in tree)
        return "0" + chr(48 + len(tree)) + "".join(chr(48 + width) for width in tree)
    site, omitted, selected = tree
    assert 45 <= site < 90
    return chr(site + 4) + pack(omitted) + pack(selected)


started = time.monotonic()
for index, line in enumerate(inputs.read_text().splitlines()):
    word, upper, program = line.split("\t")
    word, upper = int(word), int(upper)
    tree = original.certificate(word, upper, program)
    rows.append([word, upper, pack(tree)])
    if index % 500 == 0:
        print("encoded", index, "nodes", nodes, "leaves", leaves, flush=True)

data = json.dumps(rows, separators=(",", ":")).encode()
expected = "42370f430f2db8e1e3ad2b0c365f60f3ea1c409df262ddd2cb50ec8a12db3034"
if hashlib.sha256(data).hexdigest() != expected:
    raise RuntimeError("the packed cases differ from the original verified encoding")
(root / "cases.json").write_bytes(data)
record = {
    "cases": len(rows),
    "nodes": nodes,
    "leaves": leaves,
    "encoded_characters": sum(len(row[2]) for row in rows),
    "json_bytes": len(data),
    "input_sha256": hashlib.sha256(inputs.read_bytes()).hexdigest(),
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "packer_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "data_sha256": expected,
    "seconds": time.monotonic() - started,
    "scope": "Every encoded leaf was checked against the original physical interval-partition bound.",
}
(root / "packing.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
