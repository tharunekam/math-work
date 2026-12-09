"""Compare exact survivors with the original native coloring archives."""
from argparse import ArgumentParser
from hashlib import sha1, sha256
import json
from pathlib import Path
from zipfile import ZipFile

parser = ArgumentParser(description=__doc__)
parser.add_argument("results", type=Path)
parser.add_argument("original", type=Path)
args = parser.parse_args()
report = {}
for rank, directory, expected_blob in [
    (10, "rank-ten", "8c6c32d5125d2b6b897d5d35c0daf163a2559c6f"),
    (11, "rank-eleven", "0ee402402929719ea8a35e89184e3157912fcc06"),
]:
    archive = args.original / directory / "sources-and-complete-checker-receipts.zip"
    binary = archive.read_bytes()
    observed_blob = sha1(b"blob " + str(len(binary)).encode() + b"\0" + binary).hexdigest()
    assert observed_blob == expected_blob, (rank, observed_blob)
    with ZipFile(archive) as z:
        models = z.read("models.txt")
        codes = z.read("codes.txt").decode().splitlines()
    generated = (args.results / f"rank-{rank}-models.txt").read_bytes()
    original_rows = models.decode().splitlines()
    generated_rows = generated.decode().splitlines()
    assert generated_rows == sorted(set(generated_rows))
    assert len(original_rows) == len(set(original_rows))
    assert sorted(original_rows) == generated_rows, rank
    counts, sizes = {}, {}
    total = 0
    for i, (row, entry) in enumerate(zip(original_rows, codes, strict=True)):
        masks = list(map(int, row.split()))
        index, packed = map(int, entry.split())
        assert index == i and len(masks) == rank
        lines = masks + [(1 << a) | (1 << b) for a in range(13) for b in range(a)
                         if not any((m >> a) & (m >> b) & 1 for m in masks)]
        colors = {}
        for mask in lines:
            color = packed % 16
            packed //= 16
            assert color < 13 and not (colors.get(color, 0) & mask), (i, mask, color)
            colors[color] = colors.get(color, 0) | mask
        assert packed == 0 and len(lines) == len(set(lines))
        counts[len(colors)] = counts.get(len(colors), 0) + 1
        sizes[len(lines)] = sizes.get(len(lines), 0) + 1
        total += len(lines)
    report[str(rank)] = {
        "count": len(generated_rows), "originalBlob": observed_blob,
        "originalModelsSha256": sha256(models).hexdigest(),
        "sortedModelsSha256": sha256(generated).hexdigest(),
        "missing": 0, "additional": 0, "completeLinesChecked": total,
        "colorsUsed": dict(sorted(counts.items())), "completeLineCounts": dict(sorted(sizes.items())),
    }
print(json.dumps(report, indent=2))
