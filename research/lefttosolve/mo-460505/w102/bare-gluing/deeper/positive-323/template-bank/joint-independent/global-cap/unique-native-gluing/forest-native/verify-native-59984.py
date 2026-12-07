"""Reconstruct the complete native signed bitmap on both sides of removal 7#1425.

Run python3 verify-native-59984.py. Optional positional arguments provide the
original domain JSON, the all-121 proof JSON and the projection JSON, in this
order. Append --export-binary rows.bin to emit the full verified native table.
"""
import base64
import hashlib
import json
import sys
from pathlib import Path
from struct import Struct
from urllib.request import urlopen

REPO = "https://raw.githubusercontent.com/tharunekam/math-work"
B = "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/"
S = B + "template-bank/joint-independent/global-cap/"
INPUTS = [
    ("3e2e78794a1f73f8afeca9500101a240efed14b8", S + "native-36-after-seven-fragment-obstructions.json"),
    ("ca0eea2e79f9152431033d29a2dcc151e27d2deb", B + "short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1664-exhausted-121.json"),
    ("d3aaf106724d5b94b8c9188399643961d89d9f20", S + "unique-native-gluing/forest-native/native-59984-after-primary1664.json"),
]
export_path = None
packed = bytearray()
model_struct = Struct("<BH" + "HH"*13)
if "--export-binary" in sys.argv:
    index = sys.argv.index("--export-binary")
    if index + 2 != len(sys.argv):
        raise SystemExit("--export-binary and its path must be last")
    export_path = Path(sys.argv[index + 1])
    del sys.argv[index:]
if len(sys.argv) == 4:
    bank, proof, result = [json.loads(Path(f).read_text()) for f in sys.argv[1:]]
elif len(sys.argv) == 1:
    bank, proof, result = [json.load(urlopen(f"{REPO}/{ref}/{path}", timeout=40)) for ref, path in INPUTS]
else:
    raise SystemExit(__doc__)

N = 2187
def ternary_sum(a, b):
    total = 0
    place = 1
    while a or b:
        total += ((a + b) % 3) * place
        a //= 3
        b //= 3
        place *= 3
    return total

small = [[ternary_sum(a, b) for b in range(81)] for a in range(81)]
def add(a, b):
    return 81 * small[a // 81][b // 81] + small[a % 81][b % 81]
neg = [add(i, i) for i in range(N)]
rep = [min(i, neg[i]) for i in range(N)]
def pair(a, b):
    return [rep[add(a, b)], rep[add(a, neg[b])]]

spec = result["coordinate_data"]
def point(i, jump):
    return 3 * int(spec["rows"][i], 3) + (spec["phases"][i] + jump) % 3

native = []
used = {1}
for tri in spec["triples"]:
    x, y, z = [point(int(v), int(i == 2)) for i, v in enumerate(tri)]
    arms = [rep[add(a, neg[b])] for a, b in [(x,y), (y,z), (z,x)]]
    signed = add(x, add(y,z))
    hole = rep[signed]
    assert not used.intersection(arms + [hole])
    used.update(arms + [hole])
    native.append((arms, signed, hole))

def models(i, mask):
    arms, signed, hole = native[i]
    plane = [0] + [v for a in arms+[hole] for v in (a, neg[a])]
    seen = set(plane)
    templates = []
    for x in range(1, N):
        if x in seen:
            continue
        coset = [add(x, v) for v in plane]
        seen.update(coset)
        seen.update(neg[v] for v in coset)
        outer = [rep[v] for v in coset]
        if used.intersection(outer):
            continue
        templates.extend((v, a, outer) for a in outer for v in arms)
    templates.sort(key=lambda t: t[:2])
    for j, (v, a, outer) in enumerate(templates):
        second = [hole] + pair(hole, a)
        third = [a] + pair(a, v)
        short = sorted(set(outer).difference(second + third))
        assert len(short) == 4
        for k in range(4):
            bit = 4*j + k
            if mask[bit//8] & (1 << (bit % 8)):
                table = sorted([(x, signed) for x in arms] +
                               [(x, neg[a] if k & 2 else a) for x in second] +
                               [(x, neg[v] if k & 1 else v) for x in third] +
                               [(x, 0) for x in short])
                assert len(dict(table)) == 13
                yield bit + 1, table

assert (proof["hypothesis"], proof["total_residuals_excluded"]) == ([1297,33],121)
history = [tuple(z) for h in proof["case_index_and_secondary_row_history"] for z in h["excluded_case_and_row"]]
history.extend(tuple(z) for z in proof["final_case_rows"])
assert len(history) == len(set(history)) == len({case for case, row in history}) == 121
assert proof["candidate_primary_1664"]["native"] == [7,1425]
assert proof["forced_primary_1660"]["native"] == [7,1351]
before = bytearray((N*N+7)//8)
after = bytearray(len(before))
rows_before = rows_after = 0
active = []
for i, expected_count, encoded in bank["signed_domains"]:
    domain = bytearray(base64.b64decode(encoded))
    count = 0
    for row, table in models(i, domain):
        count += 1
        if (i, row) in ((0,189),(1,1492)):
            continue
        rows_before += 1
        removed = (i,row) == (7,1425)
        rows_after += not removed
        if export_path is not None and not removed:
            packed.extend(model_struct.pack(i, row, *(v for pair in table for v in pair)))
        if (1297,33) in table:
            active.append([i,row])
            key = "candidate_primary_1664" if removed else "forced_primary_1660"
            assert [list(p) for p in table] == sorted(proof[key]["table"])
        for axis, total in table:
            k = N*axis + total
            before[k//8] |= 1 << (k % 8)
            if not removed:
                after[k//8] |= 1 << (k % 8)
    assert count == expected_count
    if i == 7:
        domain[1424//8] &= ~(1 << (1424 % 8))
        assert [i, count-1,base64.b64encode(domain).decode()] == result["support_7_one_based_domain"]
assert [rows_before, rows_after] == [59985,59984]
assert active == [[7,1351],[7,1425]]
assert before == after and sum(b.bit_count() for b in after) == 100308
assert hashlib.sha256(after).hexdigest() == result["native_sha256_after"] == "390b1bbbd78bff52519754916434ee738bffc04de6aa9c9e6c170ec944c623a0"
if export_path is not None:
    assert len(packed) == 3299120
    assert hashlib.sha256(packed).hexdigest() == "1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    export_path.write_bytes(packed)
print("59985 -> 59984 rows; 941 on support 7; 100308 signed cells; D1297=33 forces native 7#1351")
