"""Authenticate a large regional ZIP and all of its Lean objects in one bounded-memory pass."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile
import time
from urllib.parse import urlsplit
from urllib.request import Request, urlopen
from http.client import IncompleteRead
import zipfile
import zlib

from read_regional_objects import inspect

BLOCK = 4 * 1024 * 1024


class OriginalArtifact:
    def __init__(self, artifact):
        self.size = artifact["size_in_bytes"]
        self.origin = f'https://nightly.link/tharunekam/math-work/actions/artifacts/{int(artifact["id"])}.zip'
        self.storage = self.origin

    def read(self, start, stop):
        if not 0 <= start < stop <= self.size:
            raise ValueError("Requested ZIP range is out of bounds")
        desired = f"bytes={start}-{stop - 1}"
        headers = {"Range": desired, "x-ms-range": desired, "Accept-Encoding": "identity",
                   "User-Agent": "W113 original regional object verifier"}
        address = self.storage
        for attempt in range(3):
            try:
                with urlopen(Request(address, headers=headers), timeout=65) as response:
                    if response.status != 206 or response.headers.get("Content-Range") != f"bytes {start}-{stop - 1}/{self.size}":
                        raise ValueError("The original artifact returned a different range")
                    location = response.url
                    data = response.read(stop - start + 1)
                if len(data) != stop - start:
                    raise ValueError("The original artifact returned a truncated range")
                if (urlsplit(location).hostname or "").endswith(".blob.core.windows.net"):
                    self.storage = location
                return data
            except (OSError, IncompleteRead, ValueError):
                if attempt == 2:
                    raise
                address = self.origin
                time.sleep(attempt + 1)

    def ranges(self):
        concurrency = 3
        with ThreadPoolExecutor(max_workers=concurrency) as executor:
            for batch in range(0, self.size, BLOCK * concurrency):
                positions = range(batch, min(batch + BLOCK * concurrency, self.size), BLOCK)
                jobs = [(start, executor.submit(self.read, start, min(start + BLOCK, self.size))) for start in positions]
                for start, job in jobs:
                    yield start, job.result()


def locate_object_payload(remote, sparse, basename):
    tail_start = max(0, remote.size - 2 * 1024 * 1024)
    sparse.seek(tail_start)
    sparse.write(remote.read(tail_start, remote.size))
    sparse.flush()
    with zipfile.ZipFile(sparse) as archive:
        matches = [member for member in archive.infolist() if Path(member.filename).name == basename]
        item, = matches
    if item.flag_bits & 1 or item.compress_type not in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED):
        raise ValueError("Unexpected original regional ZIP encoding")
    header = remote.read(item.header_offset, item.header_offset + 30)
    if header[:4] != b"PK\x03\x04":
        raise ValueError("Missing original ZIP local file header")
    name_bytes, extra_bytes = struct.unpack_from("<HH", header, 26)
    first = item.header_offset + 30 + name_bytes + extra_bytes
    last = first + item.compress_size
    if not 0 <= first < last <= remote.size or remote.size - item.compress_size > 16 * 1024 * 1024:
        raise ValueError("Unexpected large non-object members in the registered original ZIP")
    return item, first, last


def feed_verified_ranges(remote, sparse, entry, first, last, destination):
    zip_hash = hashlib.sha256()
    content_hash = hashlib.sha256()
    decompressor = zlib.decompressobj(-15) if entry.compress_type == zipfile.ZIP_DEFLATED else None
    read = code_size = size = checksum = 0

    def put(data):
        nonlocal size, checksum
        destination.write(data)
        content_hash.update(data)
        size += len(data)
        checksum = zlib.crc32(data, checksum)

    with destination:
        for start, data in remote.ranges():
            end = start + len(data)
            if start != read:
                raise ValueError("Original ZIP ranges do not cover the file in order")
            read = end
            zip_hash.update(data)
            if start < first:
                sparse.seek(start)
                sparse.write(data[:min(end, first) - start])
            if end > last:
                offset = max(start, last)
                sparse.seek(offset)
                sparse.write(data[offset - start:])
            left, right = max(start, first), min(end, last)
            if left < right:
                piece = data[left - start:right - start]
                code_size += len(piece)
                put(decompressor.decompress(piece) if decompressor else piece)
        if decompressor:
            put(decompressor.flush())
            if not decompressor.eof or decompressor.unused_data or decompressor.unconsumed_tail:
                raise ValueError("Incomplete ZIP deflate stream in original native artifact")
    sparse.flush()
    if (read, code_size, size, checksum) != (remote.size, entry.compress_size, entry.file_size, entry.CRC):
        raise ValueError("Original object ZIP length or CRC mismatch")
    return {"zip_sha256": zip_hash.hexdigest(), "object_archive_sha256": content_hash.hexdigest(),
            "object_archive_bytes": size}


def capture(region, artifact, sparse_path, remote=None):
    if remote is None:
        remote = OriginalArtifact(artifact)
    with sparse_path.open("w+b") as sparse:
        item, first, last = locate_object_payload(remote, sparse, f"W113Vega13-C{region:02d}-olean.tar.zst")
        objects = {}
        with subprocess.Popen(["zstd", "--decompress", "--stdout", "--quiet"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as decoder:
            with ThreadPoolExecutor(max_workers=1) as feeder:
                future = feeder.submit(feed_verified_ranges, remote, sparse, item, first, last, decoder.stdin)
                try:
                    with tarfile.open(fileobj=decoder.stdout, mode="r|") as archive:
                        for member in archive:
                            if not member.isfile() or Path(member.name).name != member.name or member.name in objects:
                                raise ValueError("Unexpected retained Lean object name")
                            objects[member.name] = hashlib.file_digest(archive.extractfile(member), "sha256").hexdigest()
                    while decoder.stdout.read(1024 * 1024):
                        pass
                    if decoder.wait():
                        raise ValueError("Original Zstandard stream failed its integrity check")
                    proof = future.result()
                finally:
                    if decoder.poll() is None:
                        decoder.kill()
                        decoder.wait()
    if "sha256:" + proof["zip_sha256"] != artifact["digest"]:
        raise ValueError("The complete original ZIP differs from its registered SHA256")
    return dict(proof, file_sha256=objects)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("region", type=int, choices=(4, 8))
    for name in ("artifact", "sources", "output"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--previous-zip", type=Path)
    args = parser.parse_args()
    metadata = json.loads(args.artifact.read_bytes())
    with tempfile.TemporaryDirectory(prefix="w113-native-receipt-") as temp:
        sparse = Path(temp) / "original-receipts.sparse.zip"
        verification = capture(args.region, metadata, sparse)
        report = inspect(args.region, metadata, sparse, args.sources, args.previous_zip, streamed=verification)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"run": report["run"], "verified_objects": report["verified_olean_files"],
                      "actual_export": report["regional_export"]}))

