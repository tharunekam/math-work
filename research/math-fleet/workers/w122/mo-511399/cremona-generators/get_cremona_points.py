"""Read a fixed conductor interval of the Cremona Mordell--Weil generators, not the intpts list."""
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import ast, gzip, hashlib, json, sys, urllib.request
from reverse_points import add
PIN = '6fedd3ab463a70e52061ebc0b04832ad19fd2e01'

def record(line, lo, hi, minrank):
    fields = line.decode().split()
    N = int(fields[0])
    rank = int(fields[4])
    if not lo <= N <= hi or rank < minrank or (not fields[5].startswith('[2,')):
        return None
    tors = ast.literal_eval(fields[5])
    assert len(tors) == 2 and tors[0] == 2
    a1, a2, a3, a4, a6 = ast.literal_eval(fields[3])
    A = Q(a2) + Q(a1 * a1, 4)
    B = Q(a4) + Q(a1 * a3, 2)
    C = Q(a6) + Q(a3 * a3, 4)
    ps = []
    for word in fields[6:]:
        X, Y, Z = map(int, word.strip('[]').split(':'))
        x = Q(X, Z)
        y = Q(Y, Z) + (a1 * x + a3) / 2
        assert y * y == x ** 3 + A * x * x + B * x + C
        ps.append((x, y))
    assert len(ps) == rank + 2
    r1 = ps[-2][0]
    T = None
    for _ in range(tors[1] // 2):
        T = add(T, ps[-1], A, B)
    assert T is not None and T[1] == 0 and (ps[-2][1] == 0)
    r2 = T[0]
    roots = sorted([r1, r2, -A - r1 - r2])
    assert len(set(roots)) == 3 and all((r ** 3 + A * r * r + B * r + C == 0 for r in roots))
    return {'id': 'cremona-' + fields[0] + fields[1] + fields[2], 'roots': list(map(str, roots)), 'points': [[str(x), str(y)] for x, y in ps if y], 'rank': rank, 'torsion': tors}

def collect(lo, hi, out, minrank=2):
    found = []
    hashes = {}
    for left in range(lo // 10000 * 10000, hi + 1, 10000):
        filename = f'allgens.{left:05d}-{left + 9999:05d}'
        url = f'https://raw.githubusercontent.com/JohnCremona/ecdata/{PIN}/allgens/{filename}'
        h = hashlib.sha256()
        with urllib.request.urlopen(url, timeout=30) as data:
            for line in data:
                h.update(line)
                r = record(line, lo, hi, minrank)
                if r:
                    found.append(r)
        hashes[filename] = h.hexdigest()
    Path(out).write_text(json.dumps(found, separators=(',', ':')) + '\n')
    Path(out + '.sources').write_text(json.dumps(hashes, sort_keys=True, indent=2) + '\n')
    print('models', len(found), 'point coordinates', sum((len(r['points']) for r in found)), flush=True)
if __name__ == '__main__':
    collect(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 2)
