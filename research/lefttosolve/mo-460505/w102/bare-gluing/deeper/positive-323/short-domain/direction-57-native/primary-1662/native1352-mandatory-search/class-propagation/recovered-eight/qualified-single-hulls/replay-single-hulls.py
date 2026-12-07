"""Replay donor 7#1352 single-family witnesses in F_3^7 with signed membership classes."""
import argparse
import array
import base64
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys
import zlib

N = 2187
MARKS = 3481
FLAG_SHA = "155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9"
CLASS_SHA = "76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4"
MASK_SHA = "e1eec3dfea67472965a0001902cbd9e03f80cdec8a14aa44a6cecd5946d50590"
GEOMETRY_SHA = "e766dd188d63b637155391dcba7c84e2706627852d04f6436a86d9751d749882"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def hashed_file(path, digest):
    data = path.read_bytes()
    assert sha(data) == digest, path
    return data

@lru_cache(maxsize=150000)
def op(x, y, sign=1):
    value = 0
    for place in (1, 3, 9, 27, 81, 243, 729):
        value += (x // place % 3 + sign * (y // place % 3)) % 3 * place
    return value

def axis(x, y):
    return min(op(x, y, -1), op(y, x, -1))

def family(key):
    d, t = divmod(key, N)
    axes = {axis(0,d), axis(d,t), axis(d,op(0,t,-1))}
    assert d == min(axes) and len(axes) == (3 if t else 1)
    return t, axes

def verify(record, flags, classes, fixed, previous):
    mark = record['mark']
    assert 0 <= mark < MARKS
    offset = N * mark
    t, arms = family(record['key'])
    assert all(d not in fixed and not (previous[(d*N+t)//8] >> ((d*N+t)%8) & 1) for d in arms)
    points = set(record['seeds'])
    assert len(points) == len(record['seeds'])
    assert all(0 <= x < N and flags[offset+x] == 1 for x in points)
    used = False
    counts = Counter()
    for step in record['steps']:
        kind, x, y, *extra = step
        assert x in points and 0 <= y < N
        if kind == 'transfer':
            assert not extra and classes[offset+x] == classes[offset+y]
            points.add(y)
        else:
            assert kind == 'join' and y in points
            z, d, s = extra
            assert 0 <= z < N and len({x,y,z}) == 3 and d == axis(x,y)
            assert op(op(x,y),z) == s
            required = {d, axis(x,z), axis(y,z)}
            assert all(fixed.get(q) == s or (s == t and q in arms) for q in required)
            if s == t and required == arms:
                used = True
            points.add(z)
        counts[kind] += 1
    assert used
    terminal, lab = record['terminal']
    if terminal == 'exterior':
        assert lab in points and flags[offset+lab] == 2
    else:
        assert terminal == 'capacity' and len(set(lab)) == 28 and set(lab) <= points
    counts[terminal] += 1
    counts['witnesses'] += 1
    return counts

def unpack(path):
    data = json.loads(path.read_bytes())
    raw = zlib.decompress(base64.b64decode(data['records_zlib_base64'],validate=True))
    assert sha(raw) == data['records_sha256']
    return data, json.loads(raw)

def write_json(path, obj):
    path.write_text(json.dumps(obj,separators=(',',':'))+'\n')
    
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('inputs',type=Path)
    parser.add_argument('records',type=Path)
    parser.add_argument('--merge-to',type=Path)
    args = parser.parse_args()
    flags = hashed_file(args.inputs/'physical-1352-saturated.u8',FLAG_SHA)
    classes = array.array('I')
    classes.frombytes(hashed_file(args.inputs/'classes-1352.u32',CLASS_SHA))
    assert classes.itemsize == 4
    if sys.byteorder != 'little':
        classes.byteswap()
    assert len(flags) == len(classes) == N*MARKS
    previous = hashed_file(args.inputs/'signed-1559184.bin',MASK_SHA)
    fixed = dict(tuple(map(int,line.split())) for line in (args.inputs/'known.tsv').read_text().splitlines())
    assert len(fixed) == 119 and sha((args.inputs/'known.tsv').read_bytes()) == KNOWN_SHA
    totals = Counter()
    best = {}
    scans = []
    raw_ranges = []
    paths = sorted(args.records.glob('marks-*.json'))
    raw_scan = bool(paths)
    if not paths:
        paths = sorted(args.records.glob('proofs-*.json'))
    assert paths
    for path in paths:
        data,records = unpack(path)
        if raw_scan:
            assert [data['input_flags'],data['classes_u32le'],data['input_qualified_mask'],data['input_geometry']] == [FLAG_SHA,CLASS_SHA,MASK_SHA,GEOMETRY_SHA]
            lo,hi = data['interval']
            assert [r[0] for r in data['scans']] == list(range(lo,hi))
            assert len(records)==data['unique'] and data['eligible'] == sum(r[2] for r in data['scans'])
            scans.extend(data['scans'])
            raw_ranges.append([lo,hi,data['records_sha256']])
        for record in records:
            if raw_scan:
                assert lo <= record['mark'] < hi
            totals.update(verify(record,flags,classes,fixed,previous))
            key = record['key']
            if key not in best or len(record['steps']) < len(best[key]['steps']):
                best[key] = record

    chosen = [best[k] for k in sorted(best)]
    new = bytearray(previous)
    signed = Counter()
    shortest = Counter()
    for row in chosen:
        shortest.update(verify(row,flags,classes,fixed,previous))
        t, arms = family(row['key'])
        signed['long' if t else 'short'] += 1
        for d in arms:
            cell = N*d+t
            assert not (new[cell//8] >> (cell%8) & 1)
            new[cell//8] |= 1 << (cell%8)
    count = sum(b.bit_count() for b in new)
    assert count == 1559184 + 3*signed['long'] + signed['short']
    print(json.dumps(dict(archive_witnesses=dict(totals),unique=dict(shortest),families=dict(signed),updated_cells=count,raw_sha256=sha(new))))
    if not args.merge_to:
        return
    assert raw_scan and [r[0] for r in scans] == list(range(MARKS))
    dest = args.merge_to
    dest.mkdir(parents=True,exist_ok=True)
    for i in range(0,len(chosen),1500):
        group = chosen[i:i+1500]
        raw = (json.dumps(group,separators=(',',':'))+'\n').encode()
        write_json(dest/f'proofs-{i:05}.json',dict(keys=[group[0]['key'],group[-1]['key']],proofs=len(group),records_sha256=sha(raw),records_zlib_base64=base64.b64encode(zlib.compress(raw,9)).decode()))
    write_json(dest/'all-3481.json',dict(condition='Specimen 323, native 7#1352, equivalent to D393=1865',input_mask=MASK_SHA,initial_points=FLAG_SHA,physical_classes=CLASS_SHA,fixed_directions_sha256=KNOWN_SHA,scanner_geometry=GEOMETRY_SHA,by_mark=scans,raw_batches=raw_ranges,eligible=sum(r[2] for r in scans),contradictory_occurrences=sum(r[3] for r in scans),verified_batch_witnesses=dict(totals),deduplicated_verification=dict(shortest),signed_families=dict(signed),canonical_keys=sorted(best),updated_cells=count,bitmask_sha256=sha(new),bitmask_zlib_base64=base64.b64encode(zlib.compress(new,9)).decode()))

KNOWN_SHA = "186998bf40291b5f7ac231cae54ec73b798ac9c532595a41e0d9a796bb094ce5"
if __name__ == '__main__':
    main()
