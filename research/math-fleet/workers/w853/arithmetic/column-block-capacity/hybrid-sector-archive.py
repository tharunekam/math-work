"""Bind a whole first-distance sector to a disjoint, full-mass packet cover."""
import argparse
import hashlib
import importlib
import json
import math
from pathlib import Path
import subprocess
import tarfile
import tempfile

sector = importlib.import_module("run-hybrid-sector")
archive_files = importlib.import_module("hybrid-panel").archive_files


def verify(source, first, replay):
    index_name = f"first-{first}-index.json"
    index_file = source / index_name
    index = json.loads(index_file.read_bytes())
    n = index["n"]
    assert index["first"] == first and 1 <= first < n
    files = {index_name: index_file.read_bytes()}
    prefixes = {tuple(p) for p in index["prefixes"]}
    assert len(prefixes) == len(index["prefixes"])
    strict = identity = 0
    for prefix in sorted(prefixes):
        assert prefix[0] == first and len(set(prefix)) == len(prefix)
        assert all(1 <= x < n for x in prefix)
        # Valid partial permutations describe cylinders. Two cylinders intersect
        # only if one of their prefix strings contains the other.
        assert all(prefix[:i] not in prefixes for i in range(1, len(prefix)))
        stem = "prefix-" + "-".join(map(str, prefix))
        packet = source / (stem + ".json.gz")
        receipt = source / (stem + ".receipt.json")
        row = sector.read_verified(packet, receipt, n, prefix)
        if row is None:
            raise ValueError(f"invalid prefix {prefix}")
        if replay:
            result = subprocess.check_output([*sector.NODE, "replay", str(packet)], text=True)
            if json.loads(result) != row:
                raise ValueError(f"arithmetic replay differed at {prefix}")
        files[packet.name] = packet.read_bytes()
        files[receipt.name] = receipt.read_bytes()
        strict += int(row["receipt"]["strict"])
        identity += int(row["receipt"]["identity"])
    assert strict + identity == math.factorial(n-2) == int(index["covered"])
    assert identity == int(first == 1) == int(index["identity"])
    assert strict == int(index["strict"])
    return {"order": n, "first": first, "prefixes": len(prefixes), "strict": str(strict),
            "identity": str(identity), "covered": str(strict+identity),
            "original_root_verdict": None}, files


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("command", choices=["pack", "check"])
    ap.add_argument("first", type=int)
    ap.add_argument("manifest", type=Path)
    ap.add_argument("--source", type=Path)
    ap.add_argument("--replay", action="store_true")
    args = ap.parse_args()
    bundle = args.manifest.with_suffix(".tar.gz")
    with tempfile.TemporaryDirectory() as td:
        if args.command == "pack":
            if args.source is None: ap.error("pack requires --source")
            summary, files = verify(args.source, args.first, args.replay)
            bundle.write_bytes(archive_files(files))
        else:
            with tarfile.open(bundle) as tar:
                names = tar.getnames()
                assert len(names) == len(set(names))
                assert all(m.isfile() and Path(m.name).name == m.name for m in tar.getmembers())
                tar.extractall(td, filter="data")
            summary, files = verify(Path(td), args.first, args.replay)
            assert set(names) == set(files)
        summary["archive_sha256"] = hashlib.sha256(bundle.read_bytes()).hexdigest()
        if args.command == "pack":
            args.manifest.write_text(json.dumps(summary, indent=2) + "\n")
        else:
            assert summary == json.loads(args.manifest.read_text())
        print(json.dumps(summary))
if __name__ == "__main__":
    main()
