"""Replay the signed native-carrier pair certificates for rooted specimen 323.

Inputs are explicit: the 55-byte physical native bank (see decode-native-59984.py),
the canonical 73,237-clause TSV (see decode-canonical-73237.py), signed-9735.json,
absolute-signed-638214.json, and the directory containing pairs-*.json.
"""
from array import array
from base64 import b64decode
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import iter_unpack, Struct
import json
import sys
import zlib

N = 2187
NEG = [0] * N
for i in range(1, N):
    NEG[i] = 3 * NEG[i // 3] + ((3 - i % 3) % 3)


def plus(a, b):
    return sum(p * ((a // p + b // p) % 3) for p in (1, 3, 9, 27, 81, 243, 729))


def projective(x):
    return min(x, NEG[x])


@cache
def physical(key):
    d, t = divmod(key, N)
    arms = frozenset((d, projective(plus(d, t)), projective(plus(d, NEG[t]))))
    assert min(arms) == d and len(arms) == (3 if t else 1)
    return d, t, arms, projective(t)


def checked_bytes(data, wanted):
    assert sha256(data).hexdigest() == wanted
    return data


def json_file(path):
    return json.loads(Path(path).read_bytes())


def decode_lits(path):
    obj = json_file(path)
    raw = checked_bytes(zlib.decompress(b64decode(obj['zlib_base64'])),
                        '015a085671bd5e03ae9f788f42a01bb0c038442fb74ef642f44092e0025cb062')
    out = [tuple(sorted(k for k in r if k)) for r in iter_unpack('<III', raw)]
    assert len(out) == len(set(out)) == 9735
    return out


def unpack_pairs(path):
    obj = json_file(path)
    raw = checked_bytes(b64decode(obj['leb128_base64'], validate=True), obj['raw_sha256'])
    offset = 0

    def read_uint():
        nonlocal offset
        n = 0
        for shift in range(0, 35, 7):
            b = raw[offset]
            offset += 1
            n |= (b & 127) << shift
            if b < 128:
                return n
        raise ValueError('overlong integer')

    a = b = 0
    def donor(z):
        if z == 0:
            return None
        row, support = divmod(z - 1, 36)
        return support, row

    for _ in range(obj['first'], obj['past']):
        diff = read_uint()
        a += diff
        b = (0 if diff else b) + read_uint()
        yield a, b, read_uint(), donor(read_uint()), donor(read_uint())
    assert offset == len(raw)


def main():
    bank, canonical, primitive, mask_path, directory = sys.argv[1:]
    original = checked_bytes(Path(bank).read_bytes(),
                  '1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5')
    family = decode_lits(primitive)
    codes = set(family)
    absolute = json_file(mask_path)
    bits = checked_bytes(zlib.decompress(b64decode(absolute['bitmask_zlib_base64'])),
                         'd091cf27cbe199111b3e4be413659af2e417fc9839a45920836aa771bc622c75')
    all_source = checked_bytes(Path(canonical).read_bytes(),
                'aaa458dce4d2cd73e143f15e0dbd082694136313f0ef515b61cced7e7130cfd6')
    prior = []
    for line in all_source.splitlines():
        n, *clause = map(int, line.split())
        assert len(clause) == n
        clause = tuple(clause)
        if clause not in codes or clause == (246092, 2274615):
            prior.append(clause)
    assert len(prior) == 63503
    frequency = Counter(x for c in prior for x in c)
    earlier = defaultdict(list)
    for c in prior:
        earlier[min(c, key=lambda x: frequency[x])].append(c)

    rows, geometry, shorts, common = {}, {}, {}, {}
    for s, i, *pairs in Struct('<BH26H').iter_unpack(original):
        if (s, i) in ((19, 2815), (19, 4225)):
            continue
        signed = dict(zip(pairs[::2], pairs[1::2]))
        assert len(signed) == 13
        zeros = frozenset(d for d, t in signed.items() if t == 0)
        nonzero = sorted(set(signed.values()) - {0})
        labels = frozenset({d * N for d in zeros} |
                           {N * min(d for d in signed if signed[d] == t) + t for t in nonzero})
        assert len(labels) == 7
        rows[s, i] = labels
        geometry[s, i] = frozenset(signed)
        shorts[s, i] = zeros
        if s in common:
            common[s] &= labels
        else:
            common[s] = set(labels)
    assert len(rows) == 59982 and all(len(v) == 1 for v in common.values())
    signed_base = {N}.union(*common.values())
    marks = {}
    initial_signs = {}
    initial_holes = set()
    for s, labels in common.items():
        k, = labels
        d, t, sides, hole = physical(k)
        marks[s] = sides | {hole}
        initial_holes.add(hole)
        initial_signs.update({a: t for a in sides})
    initial_signs[1] = 0
    assert len(set.union(set(), *marks.values())) == 144
    carriers = defaultdict(list)
    owners = {}
    for key, profile in rows.items():
        rows[key] = profile - signed_base
        for k in rows[key]:
            d, t, arms, hole = physical(k)
            if t:
                assert (arms | {hole}) & marks[key[0]]
                assert owners.setdefault(k, key[0]) == key[0]
                carriers[k].append(key)
    assert len(carriers) == 33119

    @cache
    def always(a, k):
        return a == k or (a in carriers and all(k in rows[r] for r in carriers[a]))

    @cache
    def older_cube(first, second):
        if isinstance(first, tuple) and isinstance(second, tuple) and first != second:
            assert first[0] != second[0]
            overlap = geometry[first] & geometry[second]
            assert len(overlap) <= 1 and overlap <= shorts[first] and overlap <= shorts[second]
        cube = (rows[first] if isinstance(first, tuple) else {first}) | (
                rows[second] if isinstance(second, tuple) else {second})
        for k in cube:
            assert not any(all(v in cube for v in c) for c in earlier.get(k, ()))
        known = dict(initial_signs)
        holes = set(initial_holes)
        zero = {1}
        for k in cube:
            assert (bits[k // 8] >> (k % 8)) & 1 == 0
            d, t, sides, hole = physical(k)
            if t:
                assert hole not in holes
                holes.add(hole)
            else:
                zero.add(d)
            for v in sides:
                assert known.setdefault(v, t) == t
        assert holes.isdisjoint(zero)
        for x, y in combinations(zero, 2):
            assert zero.isdisjoint((projective(plus(x, y)), projective(plus(x, NEG[y]))))

    previous = (-1, -1)
    used = set()
    count = checked = donors = two = 0
    for path in sorted(Path(directory).glob('pairs-*.json')):
        shard = json_file(path)
        assert shard['first'] == count
        for a, b, j, x, y in unpack_pairs(path):
            assert previous < (a, b) and a < b
            previous = a, b
            c = family[j]
            for k in c:
                assert always(a, k) or always(b, k), (a, b, j, k)
                checked += 1
            for k, donor in ((a, x), (b, y)):
                assert bool(donor) == (k in carriers)
                if donor:
                    assert k in rows[donor] and donor[0] == owners[k]
                    donors += 1
            older_cube(x if x else a, y if y else b)
            two += bool(x and y)
            count += 1
            used.add(j)
        assert shard['past'] == count
    assert (count, checked, donors, two, len(used)) == (320158, 675808, 631086, 310928, 4275)
    print(json.dumps({'proved_signed_pairs': count, 'primitive_literals': checked,
                      'unique_source_obstructions': len(used), 'older_carrier_rows_checked': donors,
                      'with_two_prior_carriers': two, 'with_one_prior_carrier': count - two}))


if __name__ == '__main__':
    main()
