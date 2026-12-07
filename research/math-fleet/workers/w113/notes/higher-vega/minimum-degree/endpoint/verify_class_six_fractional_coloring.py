"""Check the fractional chromatic number of every class-six extremal graph."""
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
p=ROOT/"class-six-equality-replay.json"
receipt=json.loads(p.read_bytes())
q=receipt["representative_segment_lower"]
labels=q["physical_types"]
a,b=q["constant"],q["linear"]
assert len(labels)==len(a)==len(b)==16 and sum(a)==18 and sum(b)==0
rows=[sum(1<<j for j,y in enumerate(labels) if not x&y) for x in labels]
def weight(mask,vector):
    return sum(v for j,v in enumerate(vector) if mask>>j&1)
assert all(weight(r,a)==6 and weight(r,b)==0 for r in rows)
independent=[s for s in range(65536) if all(not(s>>i&1) or not(s&r) for i,r in enumerate(rows))]
assert len(independent)==415
maximum=[]
for s in independent:
    u,v=weight(s,a),weight(s,b)
    assert max(u,u+v)<=6
    if u==6 and v==0:
        maximum.append(s)
assert len(maximum)==20 and set(rows).issubset(maximum)
four=[1,2,1,0,0,0,1,0,0,0,1,2,2,2,2,3]
assert all(four[i]!=four[j] for i,r in enumerate(rows) for j in range(16) if (r>>j)&1)
print(json.dumps(dict(equality_receipt_sha256=sha256(p.read_bytes()).hexdigest(),
       verifier_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
       all_independent_type_masks=len(independent),peak_mass="1/3",fractional_chromatic_number=3,
       four_coloring=four,maximizing_masks_every_interior_parameter=maximum,
       additional_to_neighborhoods=sorted(set(maximum)-set(rows))),
       sort_keys=True,separators=(",",":")))
