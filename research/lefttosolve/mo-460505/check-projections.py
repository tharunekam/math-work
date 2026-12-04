"""Verify the three published designs and run the anchored projection search."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tempfile
import urllib.request

BASE = Path(__file__).resolve().parent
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


def main():
    cached = BASE / 'local-designs.des'
    raw = cached.read_bytes() if cached.exists() else urllib.request.urlopen(URL, timeout=30).read()
    result = []
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'projection-search'
        subprocess.run(['g++', '-std=c++20', '-O3', '-Wall', '-Wextra', str(BASE / 'ProjectionSearch.cpp'), '-o', binary], check=True)
        for i, blocks in enumerate(parse_designs(raw), start=1):
            data = ''.join(' '.join(map(str, block)) + '\n' for block in blocks)
            run = subprocess.run([binary], input=data, text=True, capture_output=True, check=True)
            search = json.loads(run.stdout)
            assert search['anchor'] == [1, 2] and search['exists'] is False
            orbits = []
            for lo in (2, 15, 28, 41, 54):
                orbit = set(range(lo, lo + 13))
                intersections = Counter(len(orbit.intersection(block)) for block in blocks)
                assert intersections == {0: 39, 1: 52, 2: 39, 3: 13}
                orbits.append({'first_label': lo, 'intersection_histogram': dict(sorted(intersections.items()))})
            result.append({'design': i, 'search': search, 'orbit_tests': orbits})
    print(json.dumps({'url': URL, 'input_sha256': DIGEST, 'results': result}, indent=2))


if __name__ == '__main__':
    main()
