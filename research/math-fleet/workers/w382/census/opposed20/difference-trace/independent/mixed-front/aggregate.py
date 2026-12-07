"""Check every disjoint cutoff receipt, both ordinal bitmaps and the 21-word census total."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
args = parser.parse_args()
rows = sorted((json.loads(p.read_text()) for p in args.output.glob("*.json")), key=lambda r: r["from"])
if not rows:
    raise ValueError("no range receipts")
expected = 0
totals = {}
tails = {}
histogram = [0] * 46
fingerprints = [sha256(), sha256()]
for row in rows:
    assert row["from"] == expected
    expected = row["to"]
    assert row["total"] == expected - row["from"]
    name = f'{row["from"]:07d}'
    buffers = []
    for j, (ext, hashed, counted) in enumerate((
            ("eligible", "eligible_left_bitmap_sha256", "prefix"),
            ("survivor", "split_left_bitmap_sha256", "surviving_left"))):
        blob = base64.b64decode((args.output / (name + "." + ext + ".b64")).read_bytes())
        assert len(blob) == (row["total"] + 7) // 8
        assert sha256(blob).hexdigest() == row[hashed]
        assert sum(b.bit_count() for b in blob) == row[counted]
        fingerprints[j].update(blob)
        buffers.append(blob)
    assert not any(b & ~a for a, b in zip(*buffers, strict=True))
    for key in ("total", "forward", "reverse", "balanced", "prefix", "incidences", "comparisons",
                "one_split_incidences", "two_split_incidences", "surviving_left"):
        totals[key] = totals.get(key, 0) + row[key]
    for key, val in row["tail_router"].items():
        tails[key] = tails.get(key, 0) + val
    histogram = [x + y for x, y in zip(histogram, row["first_bound_histogram"], strict=True)]
    assert row["two_split_incidences"] == row["tail_router"]["positive_seeds"]
    assert not row["tail_router"]["free_boards"] and not row["tail_router"]["opposed"]
assert expected == 8281508 and len(rows) == 65
assert [totals[k] for k in ("total", "forward", "reverse", "balanced", "prefix", "incidences", "comparisons")] == [
    8281508, 3699495, 3241316, 1471066, 1271022, 8478634, 133440753]
assert sum(histogram) == totals["incidences"]
assert sum(histogram[20:]) == totals["one_split_incidences"]
print(json.dumps({"ranges": len(rows), "census": totals, "tail_router": tails,
                  "first_bound_histogram": histogram,
                  "eligible_ordinal_bitmap_sha256": fingerprints[0].hexdigest(),
                  "survivor_ordinal_bitmap_sha256": fingerprints[1].hexdigest()}, indent=2))
