"""Rebuild the frozen bare incidence-class map for W102 specimen 323.

Usage: python decode_bare_labels.py MANIFEST.json OUTPUT.bin
All archive shards named in the manifest must be alongside the manifest.
The raw output uses one little-endian uint32 representative for every
(fragment, point), in lexicographic order.
"""
import argparse
import array
import base64
import hashlib
import json
import pathlib
import sys
import zlib


def digest(data):
    return hashlib.sha256(data).hexdigest()


def uleb(data):
    value = 0
    shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
            if shift > 28:
                raise ValueError("oversized incidence index")
    if shift:
        raise ValueError("truncated ULEB128 stream")


def decode(manifest_path, output_path):
    manifest = json.loads(manifest_path.read_text())
    size = manifest["physical_incidences"]
    labels = array.array("I", range(size))
    if labels.itemsize != 4:
        raise RuntimeError("a 32-bit native unsigned integer is required")
    classes = 0
    assigned = 0
    last_root = -1
    for entry in manifest["shards"]:
        path = manifest_path.parent / entry["file"]
        shard = json.loads(path.read_text())
        compressed = base64.b64decode(shard["zlib_base64"], validate=True)
        raw = zlib.decompress(compressed)
        if digest(raw) != entry["uncompressed_sha256"]:
            raise ValueError(f"{path.name} decompressed checksum mismatch")
        it = iter(uleb(raw))
        root = 0
        observed = 0
        for delta in it:
            root += delta
            child_count = next(it)
            if root <= last_root or root >= size or labels[root] != root or not child_count:
                raise ValueError("invalid or repeated class representative")
            previous = root
            for _ in range(child_count):
                child = previous + next(it)
                if not previous < child < size or labels[child] != child:
                    raise ValueError("invalid or repeated incidence")
                labels[child] = root
                previous = child
            last_root = root
            observed += child_count
            classes += 1
        if observed != entry["nonrepresentatives"]:
            raise ValueError("incomplete incidence-class shard")
        assigned += observed
    if classes != manifest["nontrivial_classes"] or assigned != manifest["nonrepresentatives"]:
        raise ValueError("wrong global group or membership count")
    if sys.byteorder != "little":
        labels.byteswap()
    raw = labels.tobytes()
    if digest(raw) != manifest["labels_u32le_sha256"]:
        raise ValueError("full labels.bin checksum mismatch")
    output_path.write_bytes(raw)
    print(f"Verified {size:,} memberships in {size-assigned:,} classes. SHA-256 {digest(raw)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=pathlib.Path)
    parser.add_argument("output", type=pathlib.Path)
    args = parser.parse_args()
    decode(args.manifest, args.output)
