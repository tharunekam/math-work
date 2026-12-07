"""Decode the verified bare specimen-323 signed-conjunction catalogue to TSV.

Usage: python3 decode-canonical-73237.py canonical-73237.json clauses.tsv
"""
from pathlib import Path
from hashlib import sha256
from base64 import b64decode
import json
import sys


def read_clauses(catalogue):
    data = b64decode(catalogue["packed_base64"], validate=True)
    offset = 0

    def read_uint():
        nonlocal offset
        result = 0
        for shift in range(0, 35, 7):
            if offset >= len(data):
                raise ValueError("truncated variable-length integer")
            byte = data[offset]
            offset += 1
            result |= (byte & 127) << shift
            if byte < 128:
                return result
        raise ValueError("overlong variable-length integer")

    dictionary = []
    value = 0
    for _ in range(read_uint()):
        value += read_uint()
        dictionary.append(value)
    assert len(dictionary) == catalogue["distinct_literals"] == 9944
    assert dictionary == sorted(set(dictionary))

    previous = []
    for _ in range(catalogue["clauses"]):
        prefix = read_uint()
        suffix = read_uint()
        assert 0 <= prefix <= len(previous) and suffix >= 1
        row = previous[:prefix]
        index = row[-1] if row else 0
        for _ in range(suffix):
            index += read_uint()
            row.append(index)
        assert row == sorted(set(row)) and row[-1] < len(dictionary)
        yield tuple(dictionary[i] for i in row)
        previous = row
    assert offset == len(data)


def main():
    source, destination = map(Path, sys.argv[1:])
    catalogue = json.loads(source.read_bytes())
    rows = list(read_clauses(catalogue))
    assert len(rows) == 73237 and rows == sorted(set(rows))
    data = "".join(f"{len(r)} " + " ".join(map(str, r)) + "\n" for r in rows).encode("ascii")
    digest = sha256(data).hexdigest()
    assert digest == catalogue["canonical_TSV_sha256"] == "aaa458dce4d2cd73e143f15e0dbd082694136313f0ef515b61cced7e7130cfd6"
    destination.write_bytes(data)
    print(f"{len(rows)} clauses, {len(data)} bytes, sha256 {digest}")


if __name__ == "__main__":
    main()
