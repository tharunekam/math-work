"""Check the original D889 equivalence and its signed projection.

Pass four JSON paths in order: six-table certificate, original 665610 mask,
physical short-companion corpus, and D889 signed projection.
"""
import base64
import hashlib
import json
import sys
import zlib
from pathlib import Path

six, baseline, archive, result = [json.loads(Path(path).read_text()) for path in sys.argv[1:]]
def unpack(encoded, checksum):
    data = zlib.decompress(base64.b64decode(encoded, validate=True))
    assert hashlib.sha256(data).hexdigest() == checksum
    return data

bitmap = unpack(baseline["bitmask_zlib_base64"], baseline["bitmask_sha256"])
axes = six["axes"]
assert len(set(axes)) == 13 and {15, 255, 889}.issubset(axes)
all_tables = sorted(six["kept"] + six["lost"], key=lambda r: r["index"])
assert len(all_tables) == 108
assert [r["index"] for r in all_tables] == list(range(108))
assert len({tuple(r["D"]) for r in all_tables}) == 108
eligible = []
for row in all_tables:
    signed = row["D"]
    assert signed[axes.index(15)] == 255
    failed = []
    for d,t in zip(axes,signed):
        k = 2187*d+t
        if bitmap[k//8] & (1 << (k%8)):
            failed.append([d,t])
    assert failed == row["excluded"]
    if not failed:
        eligible.append(row)
assert len(eligible) == 6
native = sorted(result["all_six_rows"], key=lambda r: r["id"])
assert sorted(r["D"] for r in native) == sorted(r["D"] for r in eligible)
assert all(r["support"] == 0 and r["live"] for r in native)
donors = []
for row in native:
    D = row["D"]
    assert (D[axes.index(889)]==261) == (D[axes.index(255)] in (1357,1895))
    if D[axes.index(889)]==261:
        roots = set()
        for d,t in zip(axes,D):
            side = min(a for a,u in zip(axes,D) if u==t) if t else d
            roots.add(2187*side+t)
        donors.append((row["id"],roots))
assert [i for i,_ in donors] == [4577,4579]
data = unpack(archive["uleb_zlib_base64"], archive["uleb_sha256"])
def numbers(raw):
    value = shift = 0
    for byte in raw:
        value |= (byte & 127) << shift
        if byte < 128:
            yield value
            value = shift = 0
        else:
            shift += 7
    assert shift == 0

iterator = iter(numbers(data))
bans = [set() for _ in donors]
records = 0
for root in iterator:
    count = next(iterator)
    records += count
    k = 0
    for j in range(count):
        k += next(iterator)
        for n,(_,terms) in enumerate(donors):
            if root in terms:
                bans[n].add(k)
            if k in terms:
                bans[n].add(root)
assert records == archive["directed_pairs"]
common = sorted(k for k in bans[0] & bans[1] if not bitmap[k//8] & (1 << (k%8)))
assert common == result["conditioned_absent_normalized_families"]
short = [k//2187 for k in common if k%2187 == 0]
assert short == result["conditioned_absent_short_directions"]
assert (len(common),len(short),3*len(common)-2*len(short))==(2319,14,6929)
print("108 original tables, 6 surviving, 2 root donors, 2319 excluded companions, 6929 signed cells")
