"""Decode the complete packed menu catalogue and check each physical first witness."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("result", type=Path)
parser.add_argument("--tsv", type=Path, help="write mask, frequency, first left word, first inward-right word")
args = parser.parse_args()
manifest = json.loads((args.result / "menus.index.json").read_bytes())
summary = json.loads((args.result / "summary.json").read_bytes())
data = bytearray()
for part in manifest["parts"]:
    raw = (args.result / part["name"]).read_bytes()
    assert len(data) == part["offset"] and len(raw) == part["bytes"]
    assert sha256(raw).hexdigest() == part["sha256"]
    data.extend(raw)
assert len(data) == manifest["bytes"] == summary["compact_menus_bytes"]
assert sha256(data).hexdigest() == manifest["sha256"] == summary["compact_menus_sha256"]

def integers(raw):
    value = 0
    shift = 0
    for byte in raw:
        value |= (byte & 127) << shift
        if byte & 128:
            shift += 7
        else:
            assert shift == 0 or byte > 0
            yield value
            value = shift = 0
    assert shift == 0

reverse = [int(f"{i:015b}"[::-1], 2) for i in range(32768)]
def reflect(w):
    return (reverse[w & 32767] << 30) | (reverse[(w >> 15) & 32767] << 15) | reverse[w >> 30]

minimal = {}
for line in (args.result / "minimal.tsv").read_text().splitlines():
    m, n, l, r = map(int, line.split())
    assert m not in minimal
    minimal[m] = (n, l, r)
ordered = sorted(minimal, key=lambda m: (m.bit_count(), m))
assert all(all((a & b) != a for b in ordered[i + 1:]) for i, a in enumerate(ordered))
assert len(minimal) == summary["minimal_menus"]

records = integers(data)
out = args.tsv.open("w") if args.tsv else None
frequencies = Counter()
mask = rows = total = 0
matched = set()
try:
    # strict zip raises on truncated records.
    for gap, count, left, right in zip(records, records, records, records, strict=True):
        assert gap > 0 and count > 0
        mask += gap
        assert mask < (1 << 29)
        assert left < (1 << 45) and right < (1 << 45)
        assert left.bit_count() == 21 and right.bit_count() == 20
        w = left | (reflect(right) << 45)
        actual = 0
        for d in range(1, 30):
            starts = w & (w >> d) & (w >> (2*d)) & (w >> (3*d))
            if starts:
                a = (starts & -starts).bit_length() - 1
                z = starts.bit_length() - 1
                assert z + d < 45 <= a + 2*d
                actual |= 1 << (d-1)
        assert actual == mask and any((mask & m) == m for m in ordered)
        if mask in minimal:
            assert minimal[mask] == (count, left, right)
            matched.add(mask)
        for winner in summary["winners"]:
            assert mask & winner
        rows += 1
        total += count
        frequencies[mask.bit_count()] += count
        if out:
            print(mask, count, left, right, sep="\t", file=out)
finally:
    if out:
        out.close()
assert len(matched) == len(minimal)
assert rows == manifest["rows"] == summary["distinct_menus"]
assert total == summary["counts"][-1]
print(json.dumps({"menus": rows, "pairs": total, "minimal": len(matched),
                  "population_by_number_of_differences": sorted(frequencies.items())}))
