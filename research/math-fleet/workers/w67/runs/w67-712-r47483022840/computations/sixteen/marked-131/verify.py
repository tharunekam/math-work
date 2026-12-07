"""Replay the marked E131 exclusion from the ten- and eleven-point catalogues."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import argparse
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

def read(path):
    data = path.read_bytes()
    return gzip.decompress(data) if data.startswith(b'\x1f\x8b') else data

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('small10', type=Path, help='zip10.json.gz')
    parser.add_argument('high11', type=Path, help='complete E100--102 eleven-point roster')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    small = json.loads(read(args.small10))
    n10 = [w for n in (74, 75) for w in small[f's10e{n}']]
    ten_digest = sha256(''.join(w+'\n' for w in n10).encode()).hexdigest()
    assert ten_digest == 'b64b3c079461ae74915c884dcf3d97e0e9c1273d563394f495514645e3a1ff79'
    n11 = read(args.high11)
    eleven_digest = sha256(n11).hexdigest()
    assert eleven_digest == '96cd28cdb1fe2093422c3bd75f4f689fc7822d4f92a7177be09c5ed04d5bc2e8'
    counts = Counter()
    for word in n10:
        edges = {t for t, bit in zip(combinations(range(10), 3), word, strict=True) if bit == '1'}
        for outside in combinations(range(10), 3):
            colors = set(range(10)) - set(outside)
            choices = [[c for c in colors if tuple(sorted((c, a, b))) in edges]
                       for a, b in combinations(outside, 2)]
            assert any(a != b and a != c and b != c for a in choices[0] for b in choices[1] for c in choices[2])
            counts[len(edges)] += 1
    assert counts == {74: 138480, 75: 2400}
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'central'
        subprocess.run(['g++', '-std=c++20', '-O3', str(base / 'central.cpp'), '-o', str(exe)], check=True)
        p = subprocess.run([str(exe), '131'], input=n11, capture_output=True, check=True)
    metrics = {k: int(v) for k, v in re.findall(r'(\w+)=(\d+)', p.stderr.decode())}
    assert p.stdout == b''
    assert metrics['parents'] == 164339 and metrics['flags'] == 54231870
    assert metrics['degree_ok'] == metrics['packed'] == 2965
    assert metrics['candidate_flags'] == 0
    assert 9*131-7*99-4*97 == 98
    assert 8*130+4*128+136 == 1688 < 10*169
    result = dict(order10_sha256=ten_digest, order11_sha256=eleven_digest,
                  low_packing_flags=counts, high_packing_flags=metrics,
                  order12_seven_maximum=130, order13_eight_maximum=168)
    print(json.dumps(result, indent=2))
if __name__ == '__main__':
    main()
