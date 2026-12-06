"""Independently validate original signed rows, including full labeled physical terminals."""
import argparse
import base64
import csv
import gzip
import hashlib
import json
from pathlib import Path


def order(n):
    result = n**3
    m = n
    for p in range(2, n+1):
        if m % p == 0:
            result = (result // (p*p)) * (p*p-1)
            while m % p == 0:
                m //= p
    return result


def physical(n):
    origin = (1,0,0,1)
    seen = {origin}
    level = {origin}
    ranks = []
    while level:
        ranks.append(len(level))
        nxt = set()
        for a,b,c,d in level:
            nxt.update(((b,-a,d,-c),(-b,a,-d,c),(a,a+b,c,c+d),(a,b-a,c,d-c)))
        nxt = {tuple(i % n for i in q) for q in nxt} - seen
        if not nxt:
            return ranks, level
        seen.update(nxt)
        level = nxt


def verify(row):
    n = row['n']
    ranks, proj = row['signed'], row['projective']
    assert ranks[0] == proj[0] == 1
    assert sum(ranks) == 2*sum(proj) == row['order'] == order(n)
    pure, rotated = row['translation_distances'], row['rotated_translation_distances']
    assert len(pure) == len(rotated) == n
    rec = [2*t for t in proj]+[0]
    for x,y in zip(pure, rotated):
        assert 0 <= x < len(proj) and 0 <= y < len(proj)
        rec[x] -= 1
        rec[y+1] += 1
    if rec[-1] == 0:
        rec.pop()
    assert rec == ranks and all(t > 0 for t in ranks)
    term = {tuple(v) for v in row['terminal']}
    assert len(term) == len(row['terminal']) == ranks[-1]
    for a,b,c,d in term:
        assert all(0 <= v < n for v in (a,b,c,d))
        assert (a*d-b*c) % n == 1
        assert (d,-b%n,-c%n,a) in term
        assert (a,-b%n,-c%n,d) in term
    for k in range(n):
        assert ((1,k,0,1) in term) == (pure[k] == len(ranks)-1)
        assert ((n-1,-k%n,0,n-1) in term) == (rotated[k]+1 == len(ranks)-1)
    peak = ranks.index(max(ranks))
    valley = any(a>b for a,b in zip(ranks[:peak],ranks[1:peak+1])) or any(
        a<b for a,b in zip(ranks[peak:],ranks[peak+1:]))
    assert (row['violation'] is not None) == valley
    if n <= 20:
        assert physical(n) == (ranks, term)
    return peak


def read_rows(file):
    if file.name.endswith('.jsonl'):
        return [json.loads(line) for line in file.read_text().splitlines()]
    archive = json.loads(file.read_text())
    raw = gzip.decompress(base64.b64decode(archive['gzip_base64'],validate=True))
    assert hashlib.sha256(raw).hexdigest() == archive['sha256']
    return [json.loads(line) for line in raw.splitlines()]


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument('inputs', type=Path, nargs='+')
    arg.add_argument('--enumeration', type=Path, default=Path(__file__).resolve().parent.parent)
    args = arg.parse_args()
    with (args.enumeration/'signed-sphere-polynomials-2-1024.csv').open() as stream:
        reader=csv.reader(stream)
        next(reader)
        original={int(r[0]):list(map(int,r[1:])) for r in reader}
    assert sorted(original) == list(range(2,1025))
    known = [json.loads((args.enumeration/'odd-1105-full-and-root-cells.json').read_text())['row']]
    known += json.loads((args.enumeration/'anti-diagonal-10-109-1189.json').read_text())['rows']
    extra = {v['n']:v for v in known}
    rows = {}
    for path in args.inputs:
        for row in read_rows(path):
            n = row['n']
            verify(row)
            if n in original:
                assert row['signed'] == original[n]
            if n in extra:
                assert row['signed'] == extra[n]['full_layers']
                assert row['projective'] == extra[n]['quotient_layers']
            if n in rows:
                assert row == rows[n]
            rows[n] = row
    print(json.dumps({'levels':sorted(rows),'full_group_elements':sum(v['order'] for v in rows.values()),
                      'violations':[n for n,v in rows.items() if v['violation'] is not None]}))


if __name__ == '__main__':
    main()
