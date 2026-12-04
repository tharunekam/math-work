"""Enumerate rooted mitres in the two Steiner triple systems on thirteen points."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import re
from urllib.request import urlopen

SOURCE = "https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-13-3-1.des"
EXPECTED = "3c3878855f3715d60b2cc58bc3adf8585ac5015550c312f82fbfe93457541ea2"


def check_system(lines):
    points = set(range(1, 14))
    assert len(lines) == 26
    pair_counts = Counter(p for line in lines for p in combinations(sorted(line), 2))
    assert len(pair_counts) == 78 and set(pair_counts.values()) == {1}
    root_counts = []
    for root in sorted(points):
        mates = {x: next(iter(line - {root, x})) for line in lines if root in line
                 for x in line - {root}}
        assert set(mates) == points - {root}
        complementary = {frozenset({line, image}) for line in lines if root not in line
                         if (image := frozenset(mates[x] for x in line)) in lines}
        assert all(len(pair) == 2 for pair in complementary)
        root_counts.append(len(complementary))
    return {"root_counts": root_counts, "total": sum(root_counts)}


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path)
    args = parser.parse_args()
    raw = args.input.read_bytes() if args.input else urlopen(SOURCE, timeout=25).read()
    assert sha256(raw).hexdigest() == EXPECTED
    result = []
    for section in re.findall(r"blocks := (.*?)isBinary", raw.decode(), re.S):
        triples = re.findall(r"\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]", section)
        result.append(check_system({frozenset(map(int, t)) for t in triples}))
    assert len(result) == 2
    assert [sorted(item["root_counts"]) for item in result] == [[0]*13, [0]*6+[1]*4+[2]*3]
    print(json.dumps({"source": SOURCE, "sha256": EXPECTED, "results": result}, indent=2))


if __name__ == "__main__":
    main()
