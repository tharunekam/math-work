"""Decode the three published S(2,6,66) block tables, verifying their digest."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import re
import urllib.request

URL = 'https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des'
DIGEST = 'b6650e1604d2efeb0680138a2fd7e041f4ac0b83ec577e2b1a4e7da0639cce16'


def parse_designs(raw):
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    sections = raw.decode('ascii').split('blocks :=')[1:]
    assert len(sections) == 3
    for section in sections:
        values = re.findall(r'\[\s*\d+(?:,\s*\d+){5}\s*\]', section.split('isBinary')[0])
        blocks = [tuple(map(int, re.findall(r'\d+', value))) for value in values]
        assert len(blocks) == 143
        pairs = Counter(pair for block in blocks for pair in combinations(sorted(block), 2))
        assert pairs == Counter(combinations(range(1, 67), 2))
        yield blocks


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    raw = args.source.read_bytes() if args.source else urllib.request.urlopen(URL, timeout=30).read()
    rows = [" ".join(map(str, row)) for design in parse_designs(raw) for row in design]
    args.out.write_text("\n".join(rows) + "\n", encoding="ascii")
