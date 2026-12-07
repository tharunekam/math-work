"""Restore the pinned split public-import artifacts with one compressed part on disk at once.

Read a private JSON map from standard input. Each key is 'manifest.json' or 'part-NN',
and each value has the GitHub artifact's sha256 plus a local path or signed download_url.
The resulting receipt contains only hashes, source revisions, and object counts.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tarfile
import tempfile
import threading
import urllib.request
import zipfile

PIN = {
    "lean": "819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
    "formalConjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "artifact": 15987791827,
    "artifactSHA256": "a6bc998a0e8051f9a6c5f6a33fb3d778b29ddee5ceaf364a1f83426a97fd8822",
    "originalArtifact": 15933753073,
    "originalSHA256": "d2bb5834413013e29001e69429c475f711c2324305cb26e04ce55ed968d21b11",
}
BLOCK = 1024 * 1024


def digest_copy(reader, writer, aggregate=None):
    size = 0
    digest = hashlib.sha256()
    while data := reader.read(BLOCK):
        digest.update(data)
        if aggregate is not None:
            aggregate.update(data)
        writer.write(data)
        size += len(data)
    return size, digest.hexdigest()


def archive_member(name, locator, temp_dir, receive):
    with tempfile.TemporaryFile(dir=temp_dir) as zipped:
        if "path" in locator:
            source = Path(locator["path"]).open("rb")
        else:
            try:
                source = urllib.request.urlopen(locator["download_url"], timeout=180)
            except Exception:
                raise OSError("Could not open signed artifact for " + name) from None
        with source:
            _, actual = digest_copy(source, zipped)
        if actual != locator["sha256"].removeprefix("sha256:"):
            raise ValueError("GitHub artifact SHA mismatch for " + name)
        with zipfile.ZipFile(zipped) as z:
            if z.namelist() != [name]:
                raise ValueError("Unexpected member of artifact " + name)
            with z.open(name) as member:
                return receive(member)


def materialize(index, output, temp_dir):
    manifest = archive_member("manifest.json", index["manifest.json"], temp_dir, json.load)
    if any(manifest.get(k) != v for k, v in PIN.items()):
        raise ValueError("Runtime source pin mismatch")
    parts = manifest["parts"]
    if not 1 <= len(parts) <= 12:
        raise ValueError("Incorrect part count")
    for i, part in enumerate(parts):
        if part["name"] != f"part-{i:02d}" or part["name"] not in index:
            raise ValueError("Missing or misordered artifact part")
    if output.exists():
        raise FileExistsError(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent, prefix="w48-public-") as tmp:
        staging = Path(tmp) / "sysroot"
        staging.mkdir()
        errors = []
        measured = {}
        inventory = None
        with subprocess.Popen(["zstd", "-qdc"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            def supply():
                try:
                    digest = hashlib.sha256()
                    with proc.stdin as stream:
                        for p in parts:
                            name = p["name"]
                            size, actual = archive_member(name, index[name], temp_dir,
                                lambda member: digest_copy(member, stream, digest))
                            if size != p["bytes"] or actual != p["sha256"]:
                                raise ValueError("Payload SHA or byte mismatch for " + name)
                    if digest.hexdigest() != manifest["combinedSHA256"]:
                        raise ValueError("Combined public archive SHA mismatch")
                except Exception as err:
                    errors.append(err)

            feeder = threading.Thread(target=supply, daemon=True)
            feeder.start()
            try:
                with tarfile.open(fileobj=proc.stdout, mode="r|") as bundle:
                    for info in bundle:
                        rel = PurePosixPath(info.name)
                        if not info.isfile() or rel.is_absolute() or ".." in rel.parts:
                            raise ValueError("Unexpected public-import member")
                        with bundle.extractfile(info) as src:
                            if rel.as_posix() == "imports.json":
                                if inventory is not None:
                                    raise ValueError("Duplicate object inventory")
                                inventory = json.load(src)
                                continue
                            if rel.parts[:2] != ("lib", "lean") or not str(rel).endswith((".olean", ".ir", ".ir.sig")):
                                raise ValueError("Unrecognized public object path")
                            key = PurePosixPath(*rel.parts[2:]).as_posix()
                            if key in measured:
                                raise ValueError("Duplicate public object: " + key)
                            dest = staging.joinpath(*rel.parts)
                            dest.parent.mkdir(parents=True, exist_ok=True)
                            with dest.open("xb") as target:
                                length, sha = digest_copy(src, target)
                            if length != info.size:
                                raise ValueError("Truncated public object: " + key)
                            measured[key] = (length, sha)
            except BaseException as failure:
                proc.kill()
                proc.stdout.close()
                feeder.join()
                if isinstance(failure, (EOFError, tarfile.ReadError)) and errors:
                    raise errors[0] from None
                raise
            feeder.join()
            if errors:
                raise errors[0]
            if proc.wait() != 0:
                raise RuntimeError("zstd failed")
        if inventory is None or set(inventory) != set(measured):
            raise ValueError("Object inventory mismatch")
        for key, (length, sha) in measured.items():
            if (inventory[key]["bytes"], inventory[key]["sha256"]) != (length, sha):
                raise ValueError("Verified object mismatch: " + key)
        if len(measured) != manifest["objects"] or sum(x[0] for x in measured.values()) != manifest["uncompressedObjectBytes"]:
            raise ValueError("Total object or byte count mismatch")
        (staging / "imports.json").write_text(json.dumps(inventory, separators=(",", ":")))
        receipt = {**manifest, "zipSHA256": {p: v["sha256"] for p, v in index.items()},
                   "verifiedObjectCount": len(measured)}
        (staging / "restore-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
        staging.rename(output)
    print(json.dumps({"output": str(output), "objects": len(measured),
                      "combinedSHA256": manifest["combinedSHA256"]}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("--part-temp", type=Path, default=None)
    opts = parser.parse_args()
    materialize(json.load(sys.stdin), opts.output, opts.part_temp)
