"""Merge verified low-label square inventories into the recovered positive catalogue."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile


def decode_deltas(data):
    values = []
    number = shift = current = 0
    for byte in data:
        number |= (byte & 127) << shift
        if byte & 128:
            shift += 7
            continue
        if number <= 0:
            raise ValueError("Invalid catalogue delta")
        current += number
        if current.bit_length() > 126:
            raise ValueError("Mask exceeds 126")
        values.append(current)
        number = shift = 0
    if shift:
        raise ValueError("Incomplete final delta")
    return values


def encode_deltas(values):
    result = bytearray()
    previous = 0
    for value in values:
        delta = value - previous
        if delta <= 0:
            raise ValueError("Masks are not in strict ascending order")
        while delta >= 128:
            result.append(128 | (delta & 127))
            delta >>= 7
        result.append(delta)
        previous = value
    return bytes(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("joined_zip", type=Path)
    parser.add_argument("supplements", type=Path)
    parser.add_argument("merged_delta", type=Path)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    archive = args.joined_zip.read_bytes()
    if hashlib.sha256(archive).hexdigest() != "3fadb5c8b60e39ebf5cd564655c89a7390e1e447dd071c72002be2462b334418":
        raise ValueError("The recovered archive changed")
    with ZipFile(args.joined_zip) as zipped:
        data = gzip.decompress(zipped.read("combined.delta.gz"))
    if hashlib.sha256(data).hexdigest() != "56f118abc1cc8f24ca15841701de12d1ef31e2f8cbccacd85d79fe5063a4f6cc":
        raise ValueError("The historical positive mask stream changed")
    values = decode_deltas(data)
    if len(values) != 1_047_721:
        raise ValueError("Unexpected historical catalogue size")
    original = set(values)
    additions = {int(mask, 16) for mask in json.loads(args.supplements.read_text())}
    if not additions or any(number <= 0 or number.bit_length() > 126 for number in additions):
        raise ValueError("Supplementary low-label rows must fit the indexed engine")
    merged = sorted(original | additions)
    output = encode_deltas(merged)
    if decode_deltas(output) != merged:
        raise ValueError("Encoding did not round-trip")
    args.merged_delta.write_bytes(output)
    report = {
        "original": len(original), "supplementary": len(additions),
        "original_intersection": len(original & additions), "new": len(additions - original),
        "combined": len(merged), "bytes": len(output),
        "sha256": hashlib.sha256(output).hexdigest(),
        "supplements_sha256": hashlib.sha256(args.supplements.read_bytes()).hexdigest(),
    }
    args.receipt.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    main()
