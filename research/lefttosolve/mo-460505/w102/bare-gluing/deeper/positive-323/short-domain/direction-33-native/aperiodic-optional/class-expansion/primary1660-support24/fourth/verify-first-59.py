"""Replay the 59 fourth-host alternatives from the bare signed plane data.

Use five arguments: roster, results, fixed-host quotient, native packed catalogue,
and the directory containing the four bare physical flag shards.
"""
import base64
import hashlib
import itertools
import json
import sys
import zlib
from functools import cache
from pathlib import Path


def load(path):
    return json.loads(Path(path).read_bytes())


@cache
def digits(x):
    assert 0 <= x < 2187
    return tuple(x // 3**i % 3 for i in range(7))


def add(x, y):
    return sum((a+b) % 3 * 3**i for i, (a, b) in enumerate(zip(digits(x), digits(y))))


opp = [add(x, x) for x in range(2187)]
rep = [min(x, opp[x]) for x in range(2187)]


def axis(x, y):
    return rep[add(x, opp[y])]


def canonical(d, t):
    return min(d, axis(d, t), axis(d, opp[t])) * 2187 + t


def bare_table(catalogue):
    result = {1: 0}
    for tri in catalogue['specification']:
        points = []
        for i, row in enumerate(tri):
            n = int(''.join(str(v) for v in catalogue['rows'][row]), 3)
            points.append(3*n + (catalogue['phases'][row] + (i == 2)) % 3)
        t = add(points[0], add(*points[1:]))
        for a,b in itertools.combinations(points, 2):
            assert result.setdefault(axis(a,b), t) == t
    assert len(result) == 109
    return result


def native_rows(receipt, wanted):
    import struct
    b = zlib.decompress(base64.b64decode(receipt['grouped_zlib_base64'], validate=True))
    assert hashlib.sha256(b).hexdigest() == receipt['grouped_sha256']
    pos = 0
    matched = {}
    for index in range(36):
        support, groups = struct.unpack_from('<BH', b, pos)
        pos += 3
        assert support == index
        for _ in range(groups):
            *axes, count = struct.unpack_from('<14H', b, pos)
            pos += 28
            for _ in range(count):
                row, k, l, m, column = struct.unpack_from('<HBBBI', b, pos)
                pos += 9
                name = f'{index}:{row}'
                if name not in wanted:
                    continue
                values = [0] + [opp[axes[v&15]] if v&16 else axes[v&15] for v in (k,l,m)]
                matched[name] = [[d,values[column >> (2*i) & 3]] for i,d in enumerate(axes)]
    assert pos == len(b) and matched.keys() == wanted.keys()
    return matched


def replay(record, tables, bare, flags):
    physical = record['proof']
    tables = [dict(H) for H in tables]
    if record['reason']:
        r = record['reason']
        if r['kind'] == 'disagree':
            d = r['d']
            assert all(any(table.get(d) == t for table in tables) for t in r['values'])
            assert len(set(r['values'])) == 2
        else:
            assert r['kind'] == 'collinear_short'
            a,b,c = (r[k] for k in ('d','e','f'))
            assert len({a,b,c}) == 3 and c in (rep[add(a,b)], axis(a,b))
            assert all(any(t.get(x) == 0 for t in tables) for x in (a,b,c))
        return r['kind'], 0
    signed = dict(bare)
    for table in tables:
        for d,t in table.items():
            assert signed.setdefault(d,t) == t
    if physical['status'] == 'no_direct_contradiction':
        return 'unclassified', 0
    assert physical['status'] == 'excluded'
    f = physical['fragment']
    known = set(physical['leaves'])
    assert all(flags[f*2187+x] == 1 for x in known)
    used = set()
    for x,y,d,t,z in physical['trace']:
        assert x != y and x in known and y in known
        assert add(x,add(y,z)) == signed[d] == t and axis(x,y) == d
        assert z not in known
        known.add(z)
        if d not in bare:
            used.add(canonical(d,t))
    assert sorted(used) == physical['extra']
    assert set(physical['terminal']) <= known
    if physical['reason'] == 'capacity':
        assert len(set(physical['terminal'])) == 28
    else:
        assert physical['reason'] == 'exterior' and len(physical['terminal']) == 1
        assert flags[f*2187+physical['terminal'][0]] == 2
    return physical['reason'], len(physical['trace'])


def main():
    roster, result, source, bank = map(load, sys.argv[1:5])
    flagdir = Path(sys.argv[5])
    flags = bytearray(3481*2187)
    for start, digest in result['bare_flag_shas']:
        part = load(flagdir / f'bare-physical-flags-{start}.json')
        block = zlib.decompress(base64.b64decode(part['flags_zlib_base64'], validate=True))
        assert len(block) == part['planes'] * 2187
        assert hashlib.sha256(block).hexdigest() == digest == part['sha256']
        flags[start*2187:start*2187+len(block)] = block
    bare = bare_table(source['catalogue'])
    tables = native_rows(bank, roster['native_tables'])
    assert tables == roster['native_tables']
    ordered = [(('7:1351', f'24:{r["id"]}', f'{r["support"]}:{third}', f'19:{native}'), world)
               for r in roster['roots'] for third in r['third'] for world,native in r['worlds']]
    assert ordered == [(tuple(r['keys']), r['world']) for r in result['records']]
    counts = {}
    steps = 0
    remaining = []
    for record in result['records']:
        status, joins = replay(record, [tables[k] for k in record['keys']], bare, flags)
        counts[status] = counts.get(status,0)+1
        steps += joins
        if status == 'unclassified':
            remaining.append([record['keys'],record['world']])
    assert sum(counts.values()) == 59 and len(remaining) == 2
    print(json.dumps({'records': len(ordered), 'results': counts, 'physical_joins': steps,
                      'remaining': remaining}, sort_keys=True))


if __name__ == '__main__':
    main()
