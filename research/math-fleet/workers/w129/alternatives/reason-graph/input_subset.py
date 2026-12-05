"""Identify the original geometric inputs of the reachable resolution graph."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import json

def build(archive, geometry, output):
    with gzip.open(archive, 'rt') as stream:
        proof = json.load(stream)
    source = geometry.read_text().splitlines()
    assert source[0] == 'p cnf 1040 35751'
    clauses = [frozenset(map(int, line.split()[:-1])) for line in source[1:]]
    assert len(clauses) == len(set(clauses))
    index = {clause: i for i, clause in enumerate(clauses)}
    physical = [256*a + 16*b + c for a, b, c in combinations(range(16), 3)]
    physical.extend(4096 + 256*k + 16*a + b for k in range(1, 5) for a, b in combinations(range(16), 2))
    variable = {code: i for i, code in enumerate(physical, 1)}
    dense = [variable[code] for code in proof['physical']]
    ids = [index[frozenset(dense[v//2] * (1 if v%2 else -1) for v in row)] for row in proof['inputs']]
    assert ids == sorted(set(ids))
    bitmap = sum(1 << i for i in ids)
    data = bitmap.to_bytes((len(clauses) + 7) // 8, 'little')
    output.write_bytes(data)
    print(len(ids), 'rows;', len(data), 'bytes;', sha256(data).hexdigest())

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ('archive', 'geometry', 'output'):
        parser.add_argument(argument, type=Path)
    options = parser.parse_args()
    build(options.archive, options.geometry, options.output)
