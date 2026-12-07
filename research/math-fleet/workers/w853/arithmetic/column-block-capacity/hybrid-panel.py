"""Package or independently replay a consecutive set of second-distance cells."""
import argparse
import gzip
import hashlib
import io
import json
import math
from pathlib import Path
import subprocess
import tarfile
import tempfile

CLI = Path(__file__).with_name("hybrid-shard.js")


def panel(n, first, start, stop, read, replay):
    if not (1 <= first < n and 1 <= start <= stop < n):
        raise ValueError("invalid distance interval")
    expected = math.factorial(n - 3)
    files = {}
    rows = []
    for second in range(start, stop + 1):
        if second == first:
            continue
        stem = f"prefix-{first}-{second}"
        packet_name, receipt_name = stem + ".json.gz", stem + ".receipt.json"
        packet = files[packet_name] = read(packet_name)
        raw = gzip.decompress(packet)
        payload = json.loads(raw)
        raw_receipt = files[receipt_name] = read(receipt_name)
        receipt = json.loads(raw_receipt)
        stats = receipt["receipt"]
        ident = int([first, second] == [1, 2])
        if (payload["n"] != n or payload["fixedPrefix"] != [first, second]
                or receipt["prefix"] != [first, second] or stats["n"] != n
                or stats["open"] != "0" or int(stats["identity"]) != ident
                or int(stats["strict"]) != expected - ident
                or receipt["sourceSHA256"] != hashlib.sha256(raw).hexdigest()):
            raise ValueError(f"invalid packet or receipt for {stem}")
        if replay:
            with tempfile.TemporaryDirectory() as td:
                path = Path(td) / packet_name
                path.write_bytes(packet)
                checked = subprocess.check_output(["node", "--max-old-space-size=96",
                                                   str(CLI), "replay", str(path)], text=True)
                if json.loads(checked) != receipt:
                    raise ValueError(f"fresh replay differed for {stem}")
        rows.append({"prefix": [first, second], "sha256": receipt["sourceSHA256"],
                     "strict": stats["strict"], "identity": stats["identity"]})
    return {"order": n, "first": first, "second": [start, stop], "panels": rows,
            "strict": str(sum(int(r["strict"]) for r in rows)),
            "identity": str(sum(int(r["identity"]) for r in rows)),
            "original_root_verdict": None}, files


def archive_files(files):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as tar:
        for name, data in sorted(files.items()):
            meta = tarfile.TarInfo(name)
            meta.size = len(data)
            tar.addfile(meta, io.BytesIO(data))
    return gzip.compress(buf.getvalue(), mtime=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parsers = parser.add_subparsers(dest="command", required=True)
    pack = parsers.add_parser("pack")
    pack.add_argument("source", type=Path)
    for key in ("order", "first", "start", "stop"):
        pack.add_argument(key, type=int)
    pack.add_argument("output", type=Path, help="destination JSON manifest")
    check = parsers.add_parser("check")
    check.add_argument("output", type=Path, help="existing JSON manifest and adjacent archive")
    check.add_argument("--replay", action="store_true", help="recompute every mathematical leaf")
    args = parser.parse_args()
    archive = args.output.with_suffix(".tar.gz")
    if args.command == "pack":
        index, files = panel(args.order, args.first, args.start, args.stop,
                             lambda name: (args.source / name).read_bytes(), False)
        data = archive_files(files)
        index["archive_sha256"] = hashlib.sha256(data).hexdigest()
        args.output.parent.mkdir(parents=True, exist_ok=True)
        archive.write_bytes(data)
        args.output.write_text(json.dumps(index, indent=2) + "\n")
    else:
        index = json.loads(args.output.read_bytes())
        data = archive.read_bytes()
        digest = index.pop("archive_sha256")
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("archive digest mismatch")
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
            def read(name):
                entry = tar.getmember(name)
                if not entry.isfile():
                    raise ValueError("expected a regular file")
                return tar.extractfile(entry).read()
            actual, files = panel(index["order"], index["first"], *index["second"], read, args.replay)
            if actual != index or sorted(tar.getnames()) != sorted(files):
                raise ValueError("manifest or file membership mismatch")
    print(json.dumps({k: index[k] for k in ("order", "first", "second", "strict", "identity")}))


if __name__ == "__main__":
    main()
