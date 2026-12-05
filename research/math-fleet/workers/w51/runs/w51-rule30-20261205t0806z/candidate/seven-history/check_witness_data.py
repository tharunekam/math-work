"""Regenerate and verify the packed finite witnesses and sparse row cache."""
from argparse import ArgumentParser
from pathlib import Path
import json
import re

parser = ArgumentParser()
parser.add_argument("--verify", type=Path, required=True)
folder = parser.parse_args().verify

def read_bank(path, name):
    text = path.read_text()
    body = text.split("private def "+name+" : Nat → Nat\n", 1)[1].split("  | _ => 0", 1)[0]
    return {int(i):int(v, 16) for i,v in re.findall(r"  \| ([0-9]+) => 0x([0-9a-f]+)", body)}

anchor = read_bank(folder/"W51ThreeRows.lean", "anchor")
packed = read_bank(folder/"W51ThreeRows.lean", "page")
bank = read_bank(folder/"W51ThreeWitness.lean", "bank")
limit, n = 3934, 14
rows = [1]
for _ in range(limit):
    r=rows[-1]
    rows.append((r<<2) ^ ((r<<1)|r))
assert anchor == {t//32: rows[t] for t in range(0, limit+1, 32)}

used = set()
different = []
maximum = 0
radius = 0
for w in range(2**n):
    observed=[]
    for b in (0,1):
        code = (bank[w//256] >> (28*(2*(w%256)+b))) % 2**28
        A, J, z = code % 4096, (code>>12)%8192, code>>25
        assert A+n<=limit and abs(J-A)<=2634
        assert all(((rows[A+k]>>(J+k))&1)==((w>>k)&1) for k in range(n))
        assert (rows[A+n]>>(J+n+1))%8==z
        maximum=max(maximum,A+n)
        radius=max(radius,abs(A-J))
        used.update(range(A,A+n+1))
        observed.append(z)
    if observed[0] != observed[1]:
        different.append(w)
assert len(different)==16382 and sorted(set(range(16384))-set(different))==[12,8204]
assert maximum==3934 and radius==2634
recomputed={}
for t in sorted(used):
    g=t//32
    recomputed[g]=recomputed.get(g,0) | (rows[t] << ((64*g+63)*(t%32)))
assert recomputed==packed
print(json.dumps({'witnesses':32768,'different_output_words':len(different),'bounded_start_indices':True,
    'last_time':maximum,'max_abs_column':radius,'individually_checked_spacetime_bits':32768*17,
    'row_anchors':len(anchor),'distinct_cached_rows':len(used),'nonempty_cache_pages':len(packed)},sort_keys=True))
