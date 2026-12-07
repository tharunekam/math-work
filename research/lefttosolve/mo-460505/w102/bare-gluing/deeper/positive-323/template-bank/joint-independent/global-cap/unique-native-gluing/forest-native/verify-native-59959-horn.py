"""Replay 23 native row obstructions, seven exhausted long families and 21 signed bits.

Run in the directory containing rows.bin, horn-340.json, c25/physical-*.json,
absolute-638214.json and native-59959-horn.json. Outputs the complete revised bitmap.
"""
from base64 import b64decode, b64encode
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
from struct import Struct
import zlib

N = 2187
neg = [0] * N
for n in range(1, N):
    neg[n] = 3 * neg[n // 3] + (3 - n % 3) % 3


def plus(x, y):
    return sum(p * ((x // p + y // p) % 3) for p in (1, 3, 9, 27, 81, 243, 729))


def rep(x):
    return min(x, neg[x])


def axes(k):
    d, t = divmod(k, N)
    return sorted({d, rep(plus(d, t)), rep(plus(d, neg[t]))})


def doc(path):
    return json.loads(Path(path).read_bytes())


def digest(data):
    return sha256(data).hexdigest()


def main():
    obj = doc('native-59959-horn.json')
    ref = doc('horn-340.json')
    horn = {a: set(values) for a, values in ref['edges']}
    assert len(horn) == 353 and sum(map(len, horn.values())) == 402
    rows = {}
    common = {}
    data = Path('rows.bin').read_bytes()
    assert digest(data) == '1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    for s, i, *pairs in Struct('<BH26H').iter_unpack(data):
        if [s, i] in obj['old_dead']:
            continue
        table = dict(zip(pairs[::2], pairs[1::2]))
        rows[s, i] = table
        canonical = {(min(d for d in table if table[d] == t) * N + t)
                     for t in set(table.values()) if t}
        if s in common:
            common[s] &= canonical
        else:
            common[s] = canonical
    assert len(rows) == 59982 and len(common) == 36 and all(len(s) == 1 for s in common.values())
    marks = {}
    for s, keys in common.items():
        k, = keys
        marks[s] = set(axes(k)) | {rep(k % N)}
    assert len(set.union(set(), *marks.values())) == 144
    original_sha = sha256()
    geometry = []
    for path in sorted(Path('c25').glob('physical-*.json')):
        obj25 = doc(path)
        raw = zlib.decompress(b64decode(obj25['zlib_base64'], validate=True))
        assert digest(raw) == obj25['raw_sha256'] and obj25['first_record'] == len(geometry)
        original_sha.update(raw)
        geometry.extend(tuple(sorted(r[:2])) for r in Struct('<3I12H').iter_unpack(raw))
    assert len(geometry) == 25011
    assert original_sha.hexdigest() == '27157fc879d38c776544016a6f991e6e6ee6826bd626cfc6b0f18a0228df8d1d'
    before = {N * d + t for values in rows.values() for d, t in values.items()}
    retired = set()
    for reason in obj['rows']:
        key = tuple(reason['native'])
        table = rows[key]
        assert sorted(table.items()) == sorted(map(tuple, reason['physical_table']))
        labels = {N * d + t for d, t in table.items()}
        a, b = reason['implication']
        assert a in labels and b in horn[a]
        labels.add(b)
        blocked = geometry[reason['physical_clause_ordinal']]
        assert blocked == tuple(reason['forbidden']) and set(blocked) <= labels
        assert key not in retired
        retired.add(key)
    assert len(retired) == 23
    after = {N * d + t for k, values in rows.items() if k not in retired for d,t in values.items()}
    assert len(before) == 100302 and len(after) == 100281
    added = set()
    for proof in obj['retired_long_families']:
        key = proof['key']
        d, t = divmod(key,N)
        assert t and d == min(axes(key))
        supporters = {model for model, table in rows.items() if table.get(d) == t}
        assert supporters == set(map(tuple, proof['carriers'])) and supporters and supporters <= retired
        assert len({s for s, i in supporters}) == 1
        s, _ = next(iter(supporters))
        assert (set(axes(key)) | {rep(t)}) & marks[s]
        added.update(N*x+t for x in axes(key))
    assert len(added) == 21 and added == before-after
    old = doc('absolute-638214.json')
    bits = bytearray(zlib.decompress(b64decode(old['bitmask_zlib_base64'],validate=True)))
    assert digest(bits) == 'd091cf27cbe199111b3e4be413659af2e417fc9839a45920836aa771bc622c75'
    for key in sorted(added):
        assert (bits[key//8] >> (key%8)) & 1 == 0
        bits[key//8] |= 1 << (key%8)
    final = digest(bits)
    assert sum(x.bit_count() for x in bits) == 638235
    assert final == '3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    result = {'specimen':323,'previous':'0ebebd8718b67547f6f6fcfd244910b55b15a617',
        'previous_count':638214,'previous_sha256':old['bitmask_sha256'],
        'proof':'native-59959-horn.json','new_canonical_families':obj['retired_long_families'],
        'added_signed_cells':[list(divmod(k,N)) for k in sorted(added)],
        'absolute_signed_cells':638235,'bitmask_sha256':final,'uncompressed_bytes':len(bits),
        'bitmask_encoding':'Compressed bytes, LSB first; offset 2187*d+t encodes the signed cell (d,t).',
        'bitmask_zlib_base64':b64encode(zlib.compress(bits,9)).decode()}
    Path('absolute-638235.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('independent original-row replay: 23 row contradictions, 7 compulsory empty long families, 21 new cells')
    print('retained 59959; absolute 638235; sha256', final)


if __name__ == '__main__':
    main()
