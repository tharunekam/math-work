"""Recover literal Lean from the six Git-backed numerical ZIPs and verify the traditional kernel's 1,955 source hashes."""
import argparse
from hashlib import sha256
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

PIN = "385499fdce772ede8df7d08b1eae1c8d809a4dc8"
PREFIX = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
PRIVATE_MAP = "cebd131e68951572f13020904c48f174621c4841c7bd151ed62c853cdd7af23c"
BANDS = [(5359, 5376), (5377, 5395), (5396, 5414),
         (5415, 5433), (5434, 5451), (5452, 5469)]


def recover(checkout, output, manifest):
    actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    if actual != PIN:
        raise ValueError("the input checkout must be the exact traditional numerical producer")
    expected = json.loads(manifest.read_bytes())["source_sha256"]
    canonical = json.dumps(expected, sort_keys=True, separators=(",", ":")).encode("ascii")
    if len(expected) != 1955 or sha256(canonical).hexdigest() != PRIVATE_MAP:
        raise ValueError("private module manifest differs from the twelve checked kernel shards")
    packet = checkout / PREFIX
    rows = sorted(json.loads((packet/"kept-six-binding-release.json").read_bytes())["numeric"],
                  key=lambda row: row["first"])
    if [(r["first"], r["last"]) for r in rows] != BANDS:
        raise ValueError("incorrect numerical bands")
    output.parent.mkdir(parents=True, exist_ok=True)
    if output.exists():
        raise ValueError("choose an unused output directory")
    with tempfile.TemporaryDirectory(dir=output.parent) as stage:
        stage = Path(stage)
        lean = stage/"lean"
        lean.mkdir()
        recovered = {}
        bands = []
        for row in rows:
            base = f"retained-{row['first']}-{row['last']}-original.zip"
            archive = packet/"archives"/base
            if not archive.is_file():
                pieces = sorted((packet/"archives").glob(base+".part-*"),
                                key=lambda p: int(p.name.rsplit("-", 1)[-1]))
                if not pieces:
                    raise ValueError("missing Git packet or split pieces: " + base)
                archive = stage/base
                with archive.open("xb") as whole:
                    for piece in pieces:
                        with piece.open("rb") as part:
                            shutil.copyfileobj(part, whole)
            with archive.open("rb") as source:
                digest = hashlib.file_digest(source, "sha256").hexdigest()
            if digest != row["digest"] or archive.stat().st_size != row["bytes"]:
                raise ValueError("Git-backed numerical packet digest differs: " + base)
            with ZipFile(archive) as z:
                entries = {}
                for member in z.namelist():
                    name = PurePosixPath(member).name
                    if name == "sources.json" or re.fullmatch(r"[A-Z]\w*\.lean", name):
                        if name in entries:
                            raise ValueError("duplicate labelled numerical source: " + name)
                        entries[name] = member
                listing = json.loads(z.read(entries["sources.json"]))
                if (listing["first"], listing["last"]) != (row["first"], row["last"]):
                    raise ValueError("wrong source manifest for " + base)
                found = {}
                for name, member in entries.items():
                    if name == "sources.json":
                        continue
                    data = z.read(member)
                    h = sha256(data).hexdigest()
                    if listing["source_sha256"].get(name) != h or recovered.get(name,h) != h:
                        raise ValueError("source identity differs: " + name)
                    found[name] = h
                    if name not in recovered:
                        (lean/name).write_bytes(data)
                    recovered[name] = h
                bands.append({"first": row["first"], "last": row["last"], "git_packet": base,
                              "sha256": digest, "source_files": len(found)})
        for name, h in expected.items():
            if recovered.get(name) != h:
                raise ValueError("the traditional checked source could not be restored: " + name)
        sizes = {path.name: path.stat().st_size for path in lean.iterdir()}
        receipt = {"source_commit": PIN, "original_bands": bands, "all_source_count": len(recovered),
                   "private_source_count": len(expected), "private_source_map_sha256": PRIVATE_MAP,
                   "all_lean_utf8_bytes": sum(sizes.values()),
                   "private_lean_utf8_bytes": sum(sizes[n] for n in expected),
                   "source_sha256": dict(sorted(recovered.items()))}
        (lean/"source-recovery.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
        lean.rename(output)
    print(json.dumps({k:v for k,v in receipt.items() if k != "source_sha256"},indent=2))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("producer", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--manifest", type=Path, default=Path(__file__).with_name("receipts")/
                     "traditional-private-source-sha256.json")
    args = cli.parse_args()
    recover(args.producer.resolve(), args.output.resolve(), args.manifest.resolve())
