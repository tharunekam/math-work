"""Join all certified first-distance sectors of order 26. --replay recomputes the arithmetic."""
import argparse
import gzip
import hashlib
import importlib
import json
import math
from pathlib import Path
import subprocess
import tarfile
import tempfile

archive = importlib.import_module("hybrid-sector-archive")
root = Path(__file__).resolve().parent
folder = root / "order26"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def packed_sector(first, replay):
    manifest = folder / f"hybrid-first-{first}.json"
    bundle = manifest.with_suffix(".tar.gz")
    with tempfile.TemporaryDirectory() as tmp, tarfile.open(bundle) as tar:
        members = tar.getmembers()
        assert all(m.isfile() and Path(m.name).name == m.name for m in members)
        assert len({m.name for m in members}) == len(members)
        tar.extractall(tmp, filter="data")
        summary, files = archive.verify(Path(tmp), first, replay)
        assert set(files) == {m.name for m in members}
    summary["archive_sha256"] = digest(bundle.read_bytes())
    assert summary == json.loads(manifest.read_bytes())
    return summary

def high_sectors(replay):
    base = folder / "first-16-to-25"
    index = json.loads((base / "index.json").read_bytes())
    rows = []
    for first, entry in zip(range(16, 26), index["rows"], strict=True):
        packet = base / f"prefix-{first}.json.gz"
        cert = json.loads((base / (packet.name + ".receipt.json")).read_bytes())
        raw = gzip.decompress(packet.read_bytes())
        data = json.loads(raw)
        assert entry == {"filename": packet.name, **cert}
        assert cert["prefix"] == [first] and data.get("fixedPrefix", [data["first"]]) == [first]
        assert cert["uncompressedSHA256"] == digest(raw)
        receipt = cert["receipt"]
        if replay:
            command = ["node", "-e", "const v=require(process.argv[1]);console.log(JSON.stringify(v.verifyShard(JSON.parse(require('fs').readFileSync(0,'utf8')))))", str(root/"verify-prefix-shard.js")]
            assert json.loads(subprocess.check_output(command, input=raw)) == receipt
        assert data["n"] == receipt["n"] == 26 and receipt["first"] == first
        assert receipt["open"] == "0" and receipt["identity"] == "0"
        assert cert["permutations"] == receipt["strict"] == str(math.factorial(24))
        rows.append({"order": 26, "first": first, "prefixes": 1, "strict": receipt["strict"],
                     "identity": "0", "covered": receipt["strict"], "packet_sha256": digest(raw)})
    assert index["n"] == 26 and index["first"] == 16 and index["last"] == 25
    assert index["covered"] == index["strict"] == str(10*math.factorial(24))
    assert index["identity"] == "0"
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = [packed_sector(i, args.replay) for i in range(1,4)]
    for first in range(4,16):
        summary, files = archive.verify(folder / "energy-hybrid", first, args.replay)
        summary["files_sha256"] = {name: digest(data) for name, data in sorted(files.items())}
        rows.append(summary)
    rows += high_sectors(args.replay)
    for i, row in enumerate(rows, start=1):
        assert row["first"] == i and row["order"] == 26
        assert int(row["identity"]) == int(i == 1)
        assert int(row["identity"]) + int(row["strict"]) == int(row["covered"]) == math.factorial(24)
    total = sum(int(row["covered"]) for row in rows)
    identity = sum(int(row["identity"]) for row in rows)
    assert len(rows) == 25 and total == math.factorial(25) and identity == 1
    result = {"order": 26, "covered": str(total), "strict": str(total-identity),
              "identity": str(identity), "first_distance_sectors": rows, "original_root_verdict": None}
    path = folder / "complete.json"
    if args.write:
        path.write_text(json.dumps(result, indent=2) + "\n")
    else:
        assert result == json.loads(path.read_bytes())
    print(json.dumps({k:v for k,v in result.items() if k != "first_distance_sectors"}))
if __name__ == "__main__":
    main()
