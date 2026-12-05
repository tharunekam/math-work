"""Independently check Schoenfield's square minimum and the catalogue's balanced witnesses."""
import hashlib
import json
import math
import re
from pathlib import Path


def square_minimum(n, bound):
    # Every 2n-element set has one increasing representative. At a prefix,
    # the least possible completion is the string of consecutive larger integers.
    width = 2 * n
    cap = bound * bound
    best = None
    first = None
    visited = 0
    def extend(start, total, prefix):
        nonlocal best, first, visited
        left = width - len(prefix)
        if left == 0:
            visited += 1
            root = math.isqrt(total)
            if root * root == total and (best is None or root < best):
                best, first = root, prefix
            return
        candidate = start
        smallest = total * math.prod(range(candidate, candidate + left))
        while smallest <= cap:
            extend(candidate + 1, total * candidate, prefix + (candidate,))
            smallest = smallest // candidate * (candidate + left)
            candidate += 1
    extend(1, 1, ())
    assert best == bound, (n, best, bound)
    return {'n': n, 'minimum_square_root': best, 'sets_examined': visited, 'square_witness': first}


def main():
    folder = Path(__file__).resolve().parent
    catalog = (folder / 'source.seq').read_text()
    table = (folder / 'bfile.txt').read_bytes()
    values = dict(tuple(map(int,line.split())) for line in table.decode().splitlines() if line.strip() and not line.startswith('#'))
    witnesses = {}
    for s in catalog.splitlines():
        match = re.search(r'For n\s*=\s*(\d+),\s*(\d+)\s*=\s*([\d* ]+)\s*=\s*([\d* ]+)\.', s)
        if not match: continue
        n, product = map(int, match.groups()[:2])
        left, right = (list(map(int,col.replace(' ','').split('*'))) for col in match.groups()[2:])
        assert len(left) == len(right) == n and len(set(left + right)) == 2*n
        assert min(left + right) > 0 and math.prod(left) == math.prod(right) == product == values[n]
        witnesses[n] = [left,right]
    assert sorted(witnesses) == list(range(2,11))
    rows = [square_minimum(n,values[n]) for n in sorted(witnesses)]
    print(json.dumps({'bfile_sha256': hashlib.sha256(table).hexdigest(), 'result': rows, 'balanced_witnesses': witnesses},indent=2))

if __name__ == '__main__':
    main()
