from collections import Counter
from itertools import combinations
from pathlib import Path
import gzip
import io
import json
import subprocess
import sys
import tarfile

root = Path(__file__).resolve().parent
receipt = json.loads((root / 'receipt.json').read_text())
repository = sys.argv[1]

def read_blob(oid):
    return subprocess.check_output(['git', '-C', repository, 'cat-file', 'blob', oid])

def source_words(data, mode):
    if mode == 'tar':
        with tarfile.open(fileobj=io.BytesIO(data)) as a:
            rows = gzip.decompress(a.extractfile('verified13.masks.gz').read())
        assert len(rows) % 36 == 0
        for start in range(0, len(rows), 36):
            bits = int.from_bytes(rows[start:start + 36], 'little')
            yield format(bits, '0286b')[::-1]
    else:
        if mode == 'gzip':
            data = gzip.decompress(data)
        yield from data.decode('ascii').splitlines()

for index, (n, e, count, mode, oid) in enumerate(receipt['inputs']):
    triples = list(combinations(range(n), 3))
    hits = Counter()
    seen = 0
    for word in source_words(read_blob(oid), mode):
        assert len(word) == len(triples) and word.count('1') == e
        seen += 1
        link = [[0] * n for _ in range(n)]
        degree = [0] * n
        for flag, (a, b, c) in zip(word, triples):
            if flag == '0':
                continue
            for i, j, k in ((a,b,c),(b,a,c),(c,a,b)):
                degree[i] += 1
                link[i][j] |= 1 << k
                link[i][k] |= 1 << j
        for z in range(n):
            def independent_set(left, need):
                if need == 0:
                    return True
                while left.bit_count() >= need:
                    one = left & -left
                    left ^= one
                    if independent_set(left & ~link[z][one.bit_length()-1], need-1):
                        return True
                return False
            if not independent_set(((1 << n) - 1) ^ (1 << z), 4):
                hits[str(degree[z])] += 1
    assert seen == count
    assert dict(hits) == receipt['results'][index]['link_rank_at_most_three_by_vertex_degree']
    print(n, e, count, dict(hits))

raw = gzip.decompress(read_blob('0f77fd00f2ea3016a58c6b03f70e7f0fc2aa1abe'))
assert len(raw) == 958*70
degrees = Counter()
triples = list(combinations(range(16),3))
for start in range(0,len(raw),70):
    value = int.from_bytes(raw[start:start+70], 'little')
    assert value.bit_count() == 335
    degrees.update(str(sum((value >> i) & 1 for i,t in enumerate(triples) if v in t)) for v in range(16))
assert dict(degrees) == receipt['degree16_at_335']
print('E335 ordinary degrees', dict(degrees))
