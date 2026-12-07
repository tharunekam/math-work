"""Check complete decoding and preservation of every original physical case tree."""

from pathlib import Path
import argparse
import hashlib
import json


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("original", type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parent
data = (root / "cases.json").read_bytes()
rows = json.loads(data)
originals = {}
for line in args.original.read_text().splitlines():
    word, upper, program = line.split("\t")
    originals[int(word)] = (int(upper), program)
assert len(rows) == len(originals) == 2894
seen = set()
total_nodes = 0
total_leaves = 0
maximum_depth = 0

for word, upper, encoded in rows:
    assert word not in seen
    seen.add(word)
    position = 0
    projection = []

    def read(depth):
        global total_nodes, total_leaves, maximum_depth, position
        total_nodes += 1
        maximum_depth = max(maximum_depth, depth)
        if position >= len(encoded):
            raise ValueError("truncated tree")
        tag = encoded[position]
        position += 1
        projection.append(tag)
        if tag == "0":
            total_leaves += 1
            size = ord(encoded[position]) - 48
            position += 1
            widths = [ord(char) - 48 for char in encoded[position:position + size]]
            position += size
            assert len(widths) == size and all(1 <= width <= 23 for width in widths)
            assert sum(widths) == 45
        else:
            assert 45 <= ord(tag) - 4 < 90
            read(depth + 1)
            read(depth + 1)

    read(1)
    assert position == len(encoded)
    assert originals[word] == (upper, "".join(projection))

assert total_nodes == 99578 and total_leaves == 51236 and maximum_depth <= 64
receipt = {
    "exit_status": 0,
    "cases": len(rows),
    "nodes": total_nodes,
    "leaves": total_leaves,
    "maximum_depth": maximum_depth,
    "data_sha256": hashlib.sha256(data).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "scope": "Every byte stream preserves its exact original split tree and decodes completely.",
}
(root / "encoding.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
