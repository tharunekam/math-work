"""Reconstruct the MO314229 square-inventory census from immutable Git objects."""

import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import zipfile
import zlib


def deltas(data):
    total = delta = shift = 0
    for byte in data:
        delta |= (byte & 127) << shift
        if byte & 128:
            shift += 7
            continue
        if delta == 0:
            raise ValueError("zero inventory difference")
        total += delta
        yield total
        delta = shift = 0
    if shift:
        raise ValueError("partial LEB128 difference")


def inventories(source, raw):
    codec = source["decoder"]
    if codec == "zip-delta":
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            yield from deltas(gzip.decompress(archive.read("combined.delta.gz")))
        return
    if codec == "delta64":
        yield from deltas(base64.b64decode(raw))
        return
    if codec == "deflate-lines":
        rows = zlib.decompress(base64.b64decode(raw), -15).split()
    elif codec == "modules":
        rows = (thm[1] for dec in json.loads(raw)["declarations"]
                for thm in dec["theorems"] if len(thm) >= 4)
    elif codec == "json":
        data = json.loads(raw)
        entries = data[source["array"]] if source["array"] else data
        field = source["read"]
        if field == "mask":
            rows = entries
        elif field == "key":
            rows = (row["mask"] for row in entries)
        elif field == "record":
            rows = (row["record"][1] for row in entries)
        elif field in ("first", "row"):
            rows = (row[0] for row in entries)
        else:
            raise ValueError(field)
    else:
        raise ValueError(codec)
    for value in rows:
        yield int(value, 16)


def encode(masks):
    result = bytearray()
    previous = 0
    for mask in sorted(masks):
        delta = mask - previous
        if delta <= 0:
            raise ValueError("nonpositive inventory")
        while delta >= 128:
            result.append((delta & 127) | 128)
            delta >>= 7
        result.append(delta)
        previous = mask
    return result


def load_corpus(manifest, repo):
    masks = set()
    for source in manifest["files"]:
        blob = source["blob"]
        raw = subprocess.check_output(["git", "-C", str(repo), "cat-file", "blob", blob])
        if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != blob:
            raise ValueError(f"Git blob mismatch for {source['path']}")
        before = len(masks)
        count = 0
        for mask in inventories(source, raw):
            masks.add(mask)
            count += 1
        if (count, len(masks) - before) != (source["rows"], source["new_masks"]):
            raise ValueError(f"inventory count mismatch for {source['path']}")
    encoded = encode(masks)
    if (len(masks), len(encoded), hashlib.sha256(encoded).hexdigest()) != (
        manifest["mask_count"], manifest["encoded_size"], manifest["encoded_sha256"]
    ):
        raise ValueError("inventory census fingerprint mismatch")
    return masks, encoded


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("."))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    manifest = json.loads(Path(__file__).with_name("corpus-1445768.json").read_text())
    census, encoded = load_corpus(manifest, args.repo)
    if args.output is not None:
        args.output.write_bytes(encoded)
    print(f"{len(census)} masks, {len(encoded)} bytes, sha256={hashlib.sha256(encoded).hexdigest()}")
