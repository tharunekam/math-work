"""Recompute the extra signed-orbit exclusions from two prior native bitmaps.

Pass the 55-byte original native table bank and a checkout containing every
pinned W102 object. All document paths below are resolved in that checkout.
"""
import base64
import hashlib
import json
import struct
import subprocess
import sys
from pathlib import Path

root = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native"
physical = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/complete-3481.json"
horn_path = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json"
def read_at(commit, path):
    return json.loads(subprocess.check_output(["git", "show", commit + ":" + path]))

def deltas(text):
    data = base64.b64decode(text)
    values = []
    current = accum = shift = 0
    for n in data:
        accum |= (n & 127) << shift
        if n & 128:
            shift += 7
        else:
            current += accum
            values.append(current)
            accum = shift = 0
    assert shift == 0 and len(values) == len(set(values))
    return set(values)

def active(mask, support, row):
    index = 8192 * support + row
    return mask[index // 8] & (1 << (index % 8))

raw = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest() == "1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
mask = read_at("5e523a69c07ac05456d9c19a78b47e7ff84e3ffe", physical)
earlier = deltas(mask["all_known_companions"]["delta_uleb128_b64"])
assert len(earlier) == 45643
entry = read_at("26f0b5c040f619d48e2b321b2108f38a2eb0fb7b", root+"/root-246581/all-fragments-native-3885.json")
started = set()
remains = set()
refs = [(427,"34896441e7a3b49fa0fec4be74fde299430d3529","20432a3c19a4865168f2fa0d2501b2229115eef1"),
        (428,"d74a8139f66cc19ad2db8946f8a2e7cd8defb415","c60c93de277267657f74e46a44079d753b548c8b")]
for choice, before_ref, after_ref in refs:
    prior = read_at(before_ref, root+f"/root-246581/native-{choice}.json")
    expected = read_at(after_ref, root+f"/root-246581/all-fragments-native-{choice}.json")
    bits = base64.b64decode(prior["raw_base64"])
    produced = bytearray(len(bits))
    for s, row, *cells in struct.iter_unpack("<BH26H", raw):
        if not active(bits, s, row):
            continue
        per_sum = {}
        shorts = set()
        for axis, total in zip(cells[::2], cells[1::2]):
            if total:
                per_sum[total] = min(axis, per_sum.get(total, axis))
            else:
                shorts.add(2187 * axis)
        longs = {2187 * d + t for t,d in per_sum.items()}
        started.update(longs)
        if (longs | shorts) & earlier:
            continue
        remains.update(longs)
        k = 8192 * s + row
        produced[k // 8] |= 1 << (k % 8)
    assert bytes(produced) == base64.b64decode(expected["raw_base64"])
    assert hashlib.sha256(produced).hexdigest() == expected["raw_sha256"]
native_negative = started - remains - earlier
assert native_negative == deltas(entry["lost_native_families_delta_LEB128"])
edges = dict(read_at("550ff54654db96f02b74516b899959bb5af7ab8b", horn_path)["edges"])
excluded = native_negative | earlier
for x,y in entry["physical_horn_ancestors"]:
    assert y in edges[x] and y in excluded
    excluded.add(x)
assert excluded == deltas(entry["all_49528_delta_LEB128"])
assert len(native_negative) == 3871 and len(excluded) == 49528
print("Both original binary row masks agree, 3871 vanished signed carriers, "
      "14 physical Horn predecessors, 49528 conditional families.")
