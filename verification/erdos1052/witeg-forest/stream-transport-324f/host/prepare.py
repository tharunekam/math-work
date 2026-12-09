"""Prepare the exact table checker from its committed reproduction packet."""
import argparse
import hashlib
import io
from pathlib import Path
import tarfile

def extract(archive, destination):
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as bundle:
        bundle.extractall(destination, filter="data")

def merge(artifacts, destination):
    destination.mkdir(exist_ok=True)
    seen = set()
    for archive in sorted(artifacts.glob("**/part-*.tar.gz")):
        lane = int(archive.name.removeprefix("part-").removesuffix(".tar.gz"))
        if lane in seen or lane not in range(6):
            raise ValueError(f"Unexpected or duplicate worker {lane}")
        seen.add(lane)
        with tarfile.open(archive, "r:gz") as bundle:
            for entry in bundle:
                rel = Path(entry.name)
                if not entry.isfile():
                    continue
                if rel.is_absolute() or ".." in rel.parts:
                    raise ValueError(entry.name)
                target = destination / rel
                body = bundle.extractfile(entry).read()
                if target.exists():
                    if target.suffix in (".olean", ".lean") and target.read_bytes() != body:
                        raise ValueError(f"Workers disagree on {rel}")
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(body)
    if seen != set(range(6)):
        raise ValueError(f"Missing worker results: {set(range(6))-seen}")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["extract", "merge"])
    ap.add_argument("source", type=Path)
    ap.add_argument("directory", type=Path)
    args = ap.parse_args()
    if args.mode == "merge":
        merge(args.source, args.directory)
    else:
        data = args.source.read_bytes()
        expected = args.source.with_name("table.sha256").read_text().split()[0]
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError("Table source packet SHA-256 mismatch")
        extract(data, args.directory)
