"""Read rank differences with a verified checksum; write one strictly increasing ordinal per line."""
import gzip
import hashlib
from pathlib import Path
import sys

src, dest, expected_sha = sys.argv[1:]
data = gzip.decompress(Path(src).read_bytes())
if hashlib.sha256(data).hexdigest() != expected_sha:
    raise ValueError("invalid rank-list SHA-256")
delta = bits = count = 0
previous = -1
with Path(dest).open("w") as out:
    for b in data:
        delta |= (b & 127) << bits
        if b & 128:
            bits += 7
            if bits > 28:
                raise ValueError("rank difference exceeds the scope of this inventory")
            continue
        if not delta:
            raise ValueError("expected a positive rank difference")
        previous += delta
        print(previous, file=out)
        count += 1
        delta = bits = 0
    if bits:
        raise ValueError("truncated rank difference")
print(count, previous)
