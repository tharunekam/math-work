"""Check every original-coordinate proof and every edge of a finite native-host exclusion."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("tree", type=Path)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    raw = args.tree.read_bytes()
    tree = json.loads(raw)
    if tree["fixed"] != [7, 1352] or tree["excluded"][0] != 19:
        raise ValueError("outside the fixed native subtree")
    original = dict(tree["original_native_domain"])
    if "prefix" not in original:
        original["prefix"] = [original.pop("root")]
    root = tuple(tuple(x) for x in original["prefix"])
    if root != (tuple(tree["excluded"]),):
        raise ValueError("incorrect initial native choice")

    def prefix(doc):
        return tuple(tuple(x) for x in doc["prefix"])

    records = [original, *tree["successor_certificates"]]
    index = {prefix(doc): doc for doc in records}
    if len(records) != len(index):
        raise ValueError("repeated evidence at a native prefix")
    visited = set()
    leaves = 0

    def descend(key):
        nonlocal leaves
        if key not in index or key in visited:
            raise ValueError(f"missing or duplicated native proof at {key}")
        visited.add(key)
        item = index[key]
        if "contradiction" in item:
            leaves += 1
            return
        mark = item["required"]
        if mark == 7 or mark in {m for m, _ in key}:
            raise ValueError(f"already selected support {mark}")
        if not item["remaining"]:
            leaves += 1
        for row in item["remaining"]:
            descend(key + ((mark, row),))

    descend(root)
    if len(visited) != len(index):
        raise ValueError("evidence includes unreachable branches")

    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for key, doc in index.items():
            name = "_".join(f"m{m}-{i}" for m, i in key)
            (folder / (name + ".json")).write_text(json.dumps(doc, separators=(",", ":")) + "\n")
        result = folder / "verified.json"
        checker = Path(__file__).resolve().with_name("verify-signed-prefixes.py")
        subprocess.run([sys.executable, str(checker), str(args.data), str(folder), str(result)], check=True)
        proof = json.loads(result.read_bytes())
        if len(proof["records"]) != len(index):
            raise ValueError("not all native coordinate blocks were replayed")
    receipt = {"condition": [7, 1352], "excluded": list(root[0]), "independently_checked_nodes": len(index),
               "complete_terminal_leaves": leaves, "tree_raw_sha256": hashlib.sha256(raw).hexdigest(),
               "original_coordinate_replay": proof}
    args.receipt.write_text(json.dumps(receipt, separators=(",", ":")) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k != "original_coordinate_replay"}))


if __name__ == "__main__":
    main()
