"""Rebuild the small-summand projection from the pinned complete author file."""
import argparse
import hashlib
from pathlib import Path
import re


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("author_file", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = args.author_file.read_bytes()
    if git_blob(data) != "535aa15dc5a0d7c32c5d2adbb62d920546fb7357":
        raise ValueError("the supplied author file has a different Git blob")
    pattern = re.compile(r"\d+: (\d+) \+ (\d+) = (\d+) \([^)]+\)")
    lines = []
    count = 0
    highest = 0
    for row in data.decode("ascii").splitlines():
        if row.startswith("#") or not row:
            continue
        m = pattern.fullmatch(row)
        if not m:
            raise ValueError("unrecognized author row")
        a, b, c = map(int, m.groups())
        if not 0 < a <= b or a + b != c:
            raise ValueError("invalid author triple")
        if a <= 63:
            lines.append(f"{a} {b}\n")
        count += 1
        highest = max(highest, c)
    result = "".join(lines).encode("ascii")
    if (count, highest, len(lines), len(result)) != (839638, 3178648864589290499, 24391, 209360):
        raise ValueError("source projection count mismatch")
    if git_blob(result) != "539d350625603d7a8534904a903abac8a366059c":
        raise ValueError("source projection content mismatch")
    args.output.write_bytes(result)
    print(f"{count} source rows, {len(lines)} projected rows")


if __name__ == "__main__":
    main()
