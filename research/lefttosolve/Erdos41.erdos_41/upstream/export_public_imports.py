"""Extract authenticated public library objects from the retained pinned CI archive."""
import hashlib
import io
import json
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import zipfile
from pathlib import Path, PurePosixPath

ARCHIVE_ID = 15987791827
ORIGINAL_ID = 15933753073
OUTER_SHA = "a6bc998a0e8051f9a6c5f6a33fb3d778b29ddee5ceaf364a1f83426a97fd8822"
INNER_SHA = "d2bb5834413013e29001e69429c475f711c2324305cb26e04ce55ed968d21b11"
PART_SIZE = 192 * 1024 * 1024
SENTINELS = {"Mathlib.olean": 768392, "Mathlib/Analysis/SpecialFunctions/Pow/Real.olean": 451072}


def copy_hashed(source, target=None):
    digest = hashlib.sha256()
    while block := source.read(4 * 1024 * 1024):
        digest.update(block)
        if target is not None:
            target.write(block)
    return digest.hexdigest()


def add_bytes(bundle, path, data):
    item = tarfile.TarInfo(path)
    item.size = len(data)
    item.mode = 0o644
    item.mtime = 0
    bundle.addfile(item, io.BytesIO(data))


def collect(source, target):
    records = {}
    errors = []
    with subprocess.Popen(["zstd", "-qd"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:
        def supply():
            try:
                with reader.stdin:
                    shutil.copyfileobj(source, reader.stdin, length=2 * 1024 * 1024)
            except Exception as error:
                errors.append(error)
        feeder = threading.Thread(target=supply)
        feeder.start()
        with subprocess.Popen(["zstd", "-q", "-3", "-T2", "-c"], stdin=subprocess.PIPE, stdout=target) as writer:
            try:
                with tarfile.open(fileobj=reader.stdout, mode="r|") as raw, \
                     tarfile.open(fileobj=writer.stdin, mode="w|") as bundle:
                    for member in raw:
                        if not member.isfile():
                            continue
                        original = PurePosixPath(member.name)
                        if original.is_absolute() or ".." in original.parts:
                            raise ValueError("unsafe archive path")
                        name = original.as_posix()
                        marker = "/.lake/build/lib/lean/"
                        if not name.startswith("formal/.lake/packages/") or marker not in name:
                            continue
                        if not name.endswith((".olean", ".ir.sig", ".ir")):
                            continue
                        path = name.split(marker, 1)[1]
                        data = raw.extractfile(member).read()
                        digest = hashlib.sha256(data).hexdigest()
                        if path in records:
                            if records[path]["sha256"] != digest:
                                raise ValueError("conflicting package objects for " + path)
                            continue
                        records[path] = {"sha256": digest, "bytes": len(data), "original": name}
                        add_bytes(bundle, "lib/lean/" + path, data)
                    for path, size in SENTINELS.items():
                        if records.get(path, {}).get("bytes") != size:
                            raise ValueError("missing pinned sentinel " + path)
                    add_bytes(bundle, "imports.json", json.dumps(records, sort_keys=True).encode() + b"\n")
            finally:
                writer.stdin.close()
            if writer.wait() != 0:
                raise RuntimeError("public cache compression failed")
        feeder.join()
        if reader.wait() != 0 or errors:
            raise RuntimeError("source decompression failed: " + repr(errors))
    return len(records), sum(x["bytes"] for x in records.values())


def export(archive, output):
    with archive.open("rb") as source:
        if copy_hashed(source) != OUTER_SHA:
            raise ValueError("retained archive SHA256 mismatch")
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as temp:
        inner = Path(temp) / "original.zip"
        with zipfile.ZipFile(archive) as outer, outer.open(str(ORIGINAL_ID) + "-original.zip") as source, inner.open("wb") as target:
            if copy_hashed(source, target) != INNER_SHA:
                raise ValueError("original artifact SHA256 mismatch")
        packed = Path(temp) / "public.tar.zst"
        with zipfile.ZipFile(inner) as original:
            if original.namelist() != ["kernel-shared.tar.zst"]:
                raise ValueError("unexpected inner artifact")
            with original.open("kernel-shared.tar.zst") as source, packed.open("wb") as target:
                count, raw_bytes = collect(source, target)
        parts = []
        combined = hashlib.sha256()
        with packed.open("rb") as source:
            while first := source.read(min(4 * 1024 * 1024, PART_SIZE)):
                name = "part-" + str(len(parts)).zfill(2)
                if len(parts) == 12:
                    raise ValueError("public package exceeds configured part count")
                digest = hashlib.sha256()
                size = 0
                with (output / name).open("wb") as target:
                    block = first
                    while block:
                        target.write(block)
                        digest.update(block)
                        combined.update(block)
                        size += len(block)
                        if size == PART_SIZE:
                            break
                        block = source.read(min(PART_SIZE - size, 4 * 1024 * 1024))
                parts.append({"name": name, "bytes": size, "sha256": digest.hexdigest()})
    meta = {"artifact": ARCHIVE_ID, "artifactSHA256": OUTER_SHA, "originalArtifact": ORIGINAL_ID,
            "originalSHA256": INNER_SHA, "lean": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
            "formalConjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474", "objects": count,
            "uncompressedObjectBytes": raw_bytes, "combinedSHA256": combined.hexdigest(), "parts": parts}
    (output / "manifest.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta, indent=2), flush=True)


if __name__ == "__main__":
    export(Path(sys.argv[1]), Path(sys.argv[2]))
