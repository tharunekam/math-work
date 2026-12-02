#!/usr/bin/env python3
"""Restore exact frozen original research packets using only this Git checkout."""
import argparse
import hashlib
import io
from pathlib import Path, PurePosixPath
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parent
PARTS = [
    ("part-00.bin", 1250000, "7e59356b36029fa014f6a9ccc66ad0d2bcd0a3d5df6e85bb978ec27c52330029"),
    ("part-01.bin", 1250000, "bf1e3c0107afadccaee7e3f35dec680e866a594d5268314ad634c8411ee8c2ea"),
    ("part-02.bin", 1250000, "9282e64b63c818e67e1bf6cbfd0a1b7c6c51a7b94449f21166c03bbb351821fa"),
    ("part-03.bin", 1085655, "f780a15a41bc806f8f2cca2d0370f7f078deda4ba801f0b36e470061fe33264d"),
]
BUNDLE = "0c0756a516b10e460a0e3bc684b3720dfb4dbbeba8148f73beb9be0e6a27b35e"
MIRROR = "c9de9d783b1829569d29dffca8aee8eeec7d51005a4a24fa12e5ffc7d831bc61"
PREFIX = "checkpoints/root642b-20261202/"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def require(test, why):
    if not test:
        raise SystemExit("Verification failed: " + why)

def check_mirror():
    records = []
    for path in (ROOT / "sources").rglob("*"):
        if path.is_file():
            data = path.read_bytes()
            git_hash = hashlib.sha1(("blob %d\0" % len(data)).encode() + data).hexdigest()
            records.append((PREFIX + path.relative_to(ROOT).as_posix(), git_hash))
    listing = "".join(p + "\t" + h + "\n" for p, h in sorted(records))
    require(len(records) == 183 and digest(listing.encode()) == MIRROR, "183-file source mirror")
    print("PASS: 183 source/evidence files, exact Git-blob fingerprint")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "restored")
    parser.add_argument("--verify-only", action="store_true")
    args = parser.parse_args()
    check_mirror()
    expected = {}
    for line in (ROOT / "ARCHIVES.sha256").read_text().splitlines():
        if line.strip():
            h, name = line.split(None, 1)
            require(name not in expected, "duplicate manifest path")
            require(PurePosixPath(name).parts[0] == "archives" and ".." not in PurePosixPath(name).parts, name)
            expected[name] = h
    require(len(expected) == 23, "original manifest count")
    bundle = (ROOT / "archives/root642b-other-archives.zip").read_bytes()
    require(digest(bundle) == BUNDLE, "outer archive")
    with zipfile.ZipFile(io.BytesIO(bundle)) as z:
        require(z.testzip() is None and len(z.namelist()) == 22, "outer archive CRC/count")
        require(len(set(z.namelist())) == 22, "duplicate archive name")
        recovered = {name: z.read(name) for name in z.namelist()}
    data = []
    for name, size, h in PARTS:
        raw = (ROOT / "archives/pell-parts" / name).read_bytes()
        require(len(raw) == size and digest(raw) == h, name)
        data.append(raw)
    recovered["archives/Sun-Pell-prize-research-642b65f9-v2.zip"] = b"".join(data)
    require(set(recovered) == set(expected), "recovered original names")
    require(sum(map(len, recovered.values())) == 6314605, "recovered byte count")
    for name, raw in recovered.items():
        require(digest(raw) == expected[name], name)
        if name.endswith(".zip"):
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                require(z.testzip() is None, name + " CRC")
        elif name.endswith(".tar.gz"):
            with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as t:
                for member in t.getmembers():
                    if member.isfile():
                        require(len(t.extractfile(member).read()) == member.size, name)
        print("PASS:", name, len(raw))
    separate = "archives/A350417-integrated-proof-642b-v2.zip"
    require((ROOT / separate).read_bytes() == recovered[separate], "direct integrated packing archive")
    if not args.verify_only:
        for name, raw in recovered.items():
            target = args.output / name
            if target.exists():
                require(target.read_bytes() == raw, "existing output differs: " + str(target))
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
        print("Restored:", args.output.resolve())
    print("PASS: all 23 originals, 6,314,605 bytes, archive integrity and mirror verified.")

if __name__ == "__main__":
    main()
