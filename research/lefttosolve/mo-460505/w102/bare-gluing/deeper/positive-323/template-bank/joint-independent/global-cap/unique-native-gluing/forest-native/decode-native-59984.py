"""Decode the compact bare-323 native bank into 55-byte local records.

Usage: python3 decode-native-59984.py native-59984-physical.json rows.bin
   or: python3 decode-native-59984.py native-59984-physical.json native-support-19.tsv --tsv-support 19
"""
from base64 import b64decode
from hashlib import sha256
from pathlib import Path
from struct import Struct
import json
import sys
import zlib

archive = json.loads(Path(sys.argv[1]).read_text())
data = zlib.decompress(b64decode(archive["grouped_zlib_base64"], validate=True))
assert sha256(data).hexdigest() == archive["grouped_sha256"]
geometry = Struct("<13HH")
model = Struct("<HBBBI")
physical = Struct("<BH" + "HH" * 13)
neg = [0] * 2187
for i in range(1,2187):
    neg[i] = (-(i % 3)) % 3 + 3*neg[i//3]
cursor = 0
out = bytearray()
for expected_support, expected_count in enumerate(archive["support_counts"]):
    support, group_count = Struct("<BH").unpack_from(data, cursor)
    cursor += 3
    assert support == expected_support
    records = {}
    for _ in range(group_count):
        *axes, count = geometry.unpack_from(data, cursor)
        cursor += geometry.size
        assert len(set(axes)) == 13 and axes == sorted(axes)
        for _ in range(count):
            row, a, b, c, color = model.unpack_from(data,cursor)
            cursor += model.size
            assert row not in records
            signed = [0]
            for code in (a,b,c):
                axis = axes[code & 15]
                signed.append(neg[axis] if code & 16 else axis)
            values = [signed[(color >> (2*j)) & 3] for j in range(13)]
            assert values.count(0) == 4
            assert all(values.count(x) == 3 for x in signed[1:])
            records[row] = physical.pack(support, row, *(v for pair in zip(axes,values) for v in pair))
    assert len(records) == expected_count
    out.extend(b"".join(records[r] for r in sorted(records)))
assert cursor == len(data)
assert len(out) == archive["raw_model_bytes"] == 3299120
assert sha256(out).hexdigest() == archive["raw_model_sha256"] == "1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
if len(sys.argv) == 3:
    Path(sys.argv[2]).write_bytes(out)
elif len(sys.argv) == 5 and sys.argv[3] == "--tsv-support":
    chosen = int(sys.argv[4])
    if chosen not in range(36):
        raise SystemExit("Support must be 0 through 35")
    with Path(sys.argv[2]).open("w", newline="\n") as output:
        for s, index, *cells in physical.iter_unpack(out):
            if s == chosen:
                print(index, *cells, file=output)
else:
    raise SystemExit(__doc__)
print(len(out)//physical.size, len(out), sha256(out).hexdigest())
