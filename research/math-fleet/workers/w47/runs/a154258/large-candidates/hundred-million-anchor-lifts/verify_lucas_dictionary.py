"""Check every first prime on the three archived quadrillion-scale progressions.

Run with the default directory next to this script, or pass the archive directory.
The checker uses only Python's standard library. It verifies Lucas certificates
in topological order, then recomputes each prime residual from its own indices.
"""
import argparse
import gzip
import hashlib
import json
from math import prod
from pathlib import Path


def read_uint(data, cursor):
    value = 0
    shift = 0
    while cursor < len(data):
        byte = data[cursor]
        cursor += 1
        value |= (byte & 127) << shift
        if byte < 128:
            return value, cursor
        shift += 7
        if shift > 63:
            raise ValueError("oversized integer")
    raise ValueError("truncated integer")


def check_chunk(directory, entry, proved):
    data = (directory / entry["file"]).read_bytes()
    ident = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert ident == entry["git_blob"] and len(data) == entry["bytes"]
    assert data[:4] == b"LUC1"
    pos = 4

    def take():
        nonlocal pos
        value, pos = read_uint(data, pos)
        return value

    assert take() == len(proved)
    assert take() == proved[-1]
    count = take()
    assert count == entry["node_count"]
    for _ in range(count):
        delta, base, length = take(), take(), take()
        p = proved[-1] + delta
        assert delta > 0 and 2 <= base < p and length > 0
        factors = []
        last_rank = -1
        for _ in range(length):
            rank, exponent = take(), take()
            assert last_rank < rank < len(proved) and exponent > 0
            factors.append((proved[rank], exponent))
            last_rank = rank
        assert prod(q**e for q, e in factors) == p-1
        assert pow(base,p-1,p) == 1
        assert all(pow(base,(p-1)//q,p) != 1 for q,_ in factors)
        proved.append(p)
    assert pos == len(data) and proved[-1] == entry["last_prime"]


def main(directory):
    meta = json.loads((directory / "lucas-certificate-manifest.json").read_bytes())
    proved = [2]
    for entry in meta["chunks"]:
        check_chunk(directory, entry, proved)
    assert len(proved) - 1 == meta["nontrivial_prime_nodes"]
    primes = set(proved)
    low, high = meta["interval"]
    step = meta["step"]
    fib = [0,1]
    while fib[-1] <= high:
        fib.append(fib[-1] + fib[-2])
    total = 0
    for item in meta["classes"]:
        residue = item["residue"]
        payload = (directory / f"{residue}.bin.gz").read_bytes()
        assert hashlib.sha256(payload).hexdigest() == item["sha256"]
        records = gzip.decompress(payload)
        first = low + (residue-low) % step
        count = (high-first)//step + 1
        assert count == item["inputs"] and len(records) == 3*count
        for j in range(count):
            multiplicity,s,t = records[3*j:3*j+3]
            assert multiplicity > 0 and 2 <= s < len(fib) and 2 <= t < len(fib)
            assert fib[s] % 2 or fib[t] % 2
            n = first + j*step
            p = n-fib[s]-fib[t]**2
            assert p % 2 == 1 and p in primes
        total += count
    assert total == meta["inputs"]
    print(f"{total} exact admissible witnesses; {len(proved)-1} Lucas-certified primes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, nargs="?", default=Path(__file__).parent)
    main(parser.parse_args().directory)
