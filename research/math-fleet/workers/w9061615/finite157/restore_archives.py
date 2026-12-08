"""Restore and independently check the 156 committed residue trees at cutoff 157."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import zlib


def load(path):
    return json.loads(path.read_bytes())


def restore(worker, predecessor, output):
    plan_path = predecessor / "plan-eleven.json"
    if sha256(plan_path.read_bytes()).hexdigest() != "75d309f1839895da2f1a8d0471be9cd9e19c7b1a7b64a0fd2a23934b43ed41b0":
        raise ValueError("the 476-site affine plan differs from the pinned one")
    required = load(plan_path)["representatives"]
    base = load(worker / "four-prime-profile" / "census-28.json")
    current = load(worker / "four-prime-profile" / "expanded-census.json")
    known = dict(base["source_hashes"])
    for label, receipt in current["new_exact_receipts"].items():
        if label in known:
            raise ValueError("duplicate representative " + label)
        known[label] = receipt["sha256_uncompressed"]
    if len(required) != 156 or set(required) != set(known) or current["covered_normalized_profiles"] != 1155:
        raise ValueError("complete coverage of the frozen plan is required")
    output.mkdir(parents=True, exist_ok=False)
    shards = [output / f"search-input-{i}" for i in range(8)]
    for shard in shards:
        shard.mkdir()
    for index, label in enumerate(required):
        compressed = worker / "certificates" / (label + ".json.zlib")
        original = predecessor / "certificates" / (label + ".json")
        if compressed.is_file() == original.is_file():
            raise ValueError("expected one source for " + label)
        raw = zlib.decompress(compressed.read_bytes()) if compressed.is_file() else original.read_bytes()
        if sha256(raw).hexdigest() != known[label]:
            raise ValueError("source digest differs for " + label)
        (shards[index % 8] / (label + ".json")).write_bytes(raw)
    for index, shard in enumerate(shards):
        subprocess.run(["node", str(predecessor / "check-shard.mjs"), str(shard), str(index), "8"], check=True)
    return len(required)


if __name__ == "__main__":
    count = restore(*(Path(arg).resolve() for arg in sys.argv[1:]))
    print(f"Restored and independently verified {count} residue trees.")
