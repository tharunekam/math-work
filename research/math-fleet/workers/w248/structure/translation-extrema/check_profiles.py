"""Recompute even-level extremum comparisons from the two frozen W03 JSONL files."""
import argparse
import json
from hashlib import sha1
from pathlib import Path

BLOBS = {
    "crosscheck.jsonl": "d4a4ba8e6c664480cb19f2bf30e2a308feb53f44",
    "extension.jsonl": "5a31f1e5859ffd137905884aa5bfc170d257ae7f",
}


def analyze(spheres):
    previous = 0
    extrema = []
    for height in spheres:
        crossing = height - previous
        if crossing < 0:
            raise ValueError("Negative crossing count")
        extrema.append(crossing - previous)
        previous = crossing
    if previous != 0:
        raise ValueError("A crossing leaves the last sphere")
    if not all(y - x == left + right for x, y, left, right in
               zip(spheres, spheres[1:], extrema, extrema[1:])):
        raise ValueError("The two-level comparison disagrees")
    first_negative = next(i for i, e in enumerate(extrema) if e < 0)
    return {
        "first_negative": first_negative,
        "last_positive": max(i for i, e in enumerate(extrema) if e > 0),
        "internal_zero_indices": [i for i, e in enumerate(extrema) if e == 0],
        "first_positive_after_descending": next(
            (i for i, e in enumerate(extrema) if i > first_negative and e > 0), -1),
        "crossing_diff": extrema[max(0, first_negative - 2):first_negative + 2],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_directory", type=Path)
    args = parser.parse_args()
    rows = []
    for filename, expected in BLOBS.items():
        contents = (args.source_directory / filename).read_bytes()
        actual = sha1(b"blob " + str(len(contents)).encode() + b"\0" + contents).hexdigest()
        if actual != expected:
            raise ValueError(f"Unexpected Git blob for {filename}")
        for line in contents.splitlines():
            data = json.loads(line)
            if data["n"] % 2 == 0:
                rows.append({"n": data["n"], **{
                    key: analyze(data[key]) for key in ("layers", "quotient_layers")}})
    if [r["n"] for r in rows] != [*range(4, 257, 2), 512, 1024]:
        raise ValueError("Unexpected range or ordering of tested even moduli")
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
