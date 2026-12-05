"""Restrict a packed A154258 set-cover problem to the chosen classes of its first two columns."""
import argparse
import hashlib
import json
import struct
from pathlib import Path

import numpy as np


def read_matrix(path):
    raw = path.read_bytes()
    n, k = struct.unpack_from("<II", raw)
    if not 0 < n < 65536 or not 2 < k <= 1000:
        raise ValueError("invalid matrix dimensions")
    columns = []
    offset = 8
    for _ in range(k):
        width, = struct.unpack_from("<I", raw, offset)
        offset += 4
        values = np.frombuffer(raw, dtype="<u2", count=n, offset=offset)
        offset += 2*n
        if not 1 <= width <= n or int(values.max()) >= width:
            raise ValueError("invalid label table")
        columns.append((width, values))
    if offset != len(raw):
        raise ValueError("trailing bytes")
    return raw, n, columns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("label3", type=int)
    parser.add_argument("label5", type=int)
    args = parser.parse_args()
    raw, n, cols = read_matrix(args.source)
    if hashlib.sha256(raw).hexdigest() != "5b995cf804a4ed2bd703fd5c892032186d109ddda410b9961fc388de9fab2659":
        raise ValueError("unexpected full even matrix")
    if cols[0][0] != 3 or cols[1][0] != 5 or len(cols) != 104 or n != 32768:
        raise ValueError("unexpected base domains")
    if not 0 <= args.label3 < 3 or not 0 <= args.label5 < 5:
        raise ValueError("fixed classes outside the domain")
    left = np.flatnonzero((cols[0][1]!=args.label3) & (cols[1][1]!=args.label5))
    if not len(left):
        raise ValueError("first two classes already cover the full sample")
    with args.destination.open("wb") as output:
        output.write(struct.pack("<II",len(left),len(cols)-2))
        for _, values in cols[2:]:
            labels, inv = np.unique(values[left],return_inverse=True)
            output.write(struct.pack("<I",len(labels)))
            output.write(np.asarray(inv,dtype="<u2").tobytes())
    print(json.dumps({"fixed":[args.label3,args.label5],"surviving_points":len(left),
                      "columns":len(cols)-2,"packed_sha256":hashlib.sha256(args.destination.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()
