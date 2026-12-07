"""Reconstruct physical square inventories from the W101 oblong replacement receipts."""
import base64
import hashlib
import json
import sys
from pathlib import Path


def integers(data):
    value = shift = 0
    for byte in data:
        value |= (byte & 127) << shift
        if byte & 128:
            shift += 7
        else:
            yield value
            value = shift = 0
    if shift:
        raise ValueError("truncated unsigned LEB128 value")


def inventories(path):
    bundle = json.loads(path.read_text())
    rules = json.loads(Path(__file__).with_name("rule-index.json").read_text())["rules"]
    data = base64.b64decode(bundle["encoded"], validate=True)
    if hashlib.sha256(data).hexdigest() != bundle["sha256"]:
        raise ValueError("recipe data checksum mismatch")
    values = iter(integers(data))
    source = count = 0
    for delta in values:
        if delta <= 0:
            raise ValueError("source masks must strictly increase")
        source += delta
        for _ in range(next(values)):
            k, child_hex = rules[next(values)]
            bit, child = 1 << (k - 1), int(child_hex, 16)
            if not source & bit or child >= bit or (source ^ bit) & child:
                raise ValueError("inadmissible replacement")
            result = (source ^ bit) | child
            count += 1
            yield result, source, k, child
    if count != bundle["rows"]:
        raise ValueError("row count mismatch")


if __name__ == "__main__":
    for out, parent, label, child in inventories(Path(sys.argv[1])):
        print(f"{out:x} {parent:x} {label} {child:x}")
