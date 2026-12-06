"""Expand the integer certificates on 82 sites into the original width-80 checker format."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from generate import body_mask


def pack(source, destination):
    half = 41
    shapes = [(a, d, w, b) for w, b in ((4, 3), (12, 8), (18, 11), (24, 14))
              for d in range(1, 81 // (w - 1) + 1)
              for a in range(82 - (w - 1) * d) if a + (w - 1) * d >= half]
    destination.mkdir(parents=True, exist_ok=True)
    records = {}
    counts = {}
    leaves = 0
    for population, total in ((21, 19086), (22, 107)):
        plan = json.loads((source / f"{population}-manifest.json").read_bytes())
        prior = 0
        last = -1
        for part, receipt in enumerate(plan):
            path = source / f"{population}-{part:03}.jsonl"
            raw = path.read_bytes()
            assert receipt["population"] == population and receipt["part"] == part
            assert receipt["first"] == prior and receipt["bytes"] == len(raw)
            assert hashlib.sha256(raw).hexdigest() == receipt["sha256"]
            found = 0
            tips = 0

            def expand(tree):
                if tree[0] == "s":
                    _, point, yes, no = tree
                    assert type(point) is int and half <= point < 82
                    return ["s", point, expand(yes), expand(no)]
                den, weights = tree
                assert type(den) is int and den >= 0
                for i, weight in weights:
                    assert type(i) is int and 0 <= i < len(shapes)
                    assert type(weight) is int and weight > 0
                return ["l", den, [[*shapes[i], weight] for i, weight in weights]]

            for line in raw.splitlines():
                word, tree = json.loads(line)
                assert type(word) is int and last < word < 2**half and word.bit_count() == population
                assert not any(word & word >> d & word >> (2*d) & word >> (3*d)
                               for d in range(1, 41 // 3 + 1))
                if not found:
                    assert word == receipt["first_word"]
                assert word not in records
                expanded = expand(tree)
                tips += body_mask(half, word, expanded, word, ((1 << half) - 1) ^ word, 40)
                records[word] = expanded
                last = word
                found += 1
            assert found == receipt["stop"] - prior and last == receipt["last_word"]
            assert tips == receipt["leaves"] == found + receipt["splits"]
            leaves += tips
            prior += found
        assert prior == total
        counts[population] = prior
    archive = destination / "physical41.jsonl.gz"
    with archive.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw,
                                                    compresslevel=6, mtime=0) as encoded:
        for word, tree in sorted(records.items()):
            encoded.write((json.dumps([word, tree], separators=(",", ":")) + "\n").encode())
    receipt = {"width": 82, "half": half, "upper": 40, "counts": counts,
               "verified": {"profiles": len(records), "leaves": leaves},
               "physical_sha256": hashlib.sha256(archive.read_bytes()).hexdigest()}
    (destination / "width-82.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    pack(args.source, args.destination)
