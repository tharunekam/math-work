"""Verify exactly which unresolved region-00 paths already contain the proven seven-vertex row."""
import argparse
import hashlib
import json
import lzma
import subprocess
import tempfile
from pathlib import Path
import endpoint_frontier as ep

REFERENCE = "c4de683661525ee3346b70a8cc57072277408e02"
SEVEN = frozenset([2, 3, 5, 7, 8, 10, 11])
MASK = sum(1 << i for i in SEVEN)
FULL = (1 << 13) - 1


def git_bytes(*args):
    return subprocess.check_output(["git", *args])


def state_at(commit):
    with tempfile.TemporaryDirectory() as scratch:
        ep.load_inputs(Path(scratch))
        base = ep.read_base(Path(scratch), 0)
    all_splits = {path: row["mask"] for path, row in base["nodes"].items() if row["kind"] == "split"}
    pending = []
    shards = []
    for i in range(4):
        path = str(ep.state_file(0, i))
        oid = git_bytes("rev-parse", commit + ":" + path).decode().strip()
        raw = git_bytes("cat-file", "blob", oid)
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == oid
        delta = json.loads(lzma.decompress(raw))
        ep.validate_partition(base, delta, i)
        shards.append(oid)
        for key, row in delta["nodes"].items():
            if row["kind"] == "split":
                assert key not in all_splits
                all_splits[key] = row["mask"]
        pending.extend(delta["pending"])
    assert len(set(pending)) == len(pending)
    return shards, all_splits, pending


def main(commit):
    shards, splits, pending = state_at(commit)
    covered = {}
    row = [1 - 2 * int(i in SEVEN) for i in range(13)]
    for path in sorted(pending):
        for depth, side in enumerate(path):
            mask = splits[path[:depth]]
            if (side == "1" and mask == (FULL ^ MASK)) or (side == "0" and mask == MASK):
                sign = 1 if side == "1" else -1
                values = [sign * (2 * ((mask >> i) & 1) - 1) for i in range(13)]
                assert values == row
                covered[path] = path[:depth+1]
                break
    smallest = sorted(set(covered.values()))
    out = {"snapshot": commit, "shard_blobs": shards, "mask": MASK, "complement": FULL ^ MASK,
           "vertices": sorted(SEVEN), "signed_row": row, "total_pending": len(pending),
           "covered_pending": len(covered), "remaining_after_direct_reuse": len(pending) - len(covered),
           "distinct_prefixes": smallest, "proof_prefix_by_pending_path": covered,
           "original_nonpositive_lean_sha256": "857faa71e1120f34d21d65110cee1c29ae93f99f51b8ff2c0ead2946dcfd3af8"}
    if commit == REFERENCE:
        assert len(pending) == 2146 and len(covered) == 18 and len(smallest) == 12
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("commit", nargs="?", default=REFERENCE)
    args = parser.parse_args()
    print(json.dumps(main(args.commit), indent=2))
