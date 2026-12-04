"""Independently check the arbitrary-length common-exterior cycle certificate."""
from itertools import permutations,product,combinations
from pathlib import Path
import json,hashlib,datetime
root=Path(__file__).parent
def determinant(cols):
    total=0
    for p in permutations(range(4)):
        sign=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
        total+=sign*cols[p[0]][0]*cols[p[1]][1]*cols[p[2]][2]*cols[p[3]][3]
    return total
def matrix(y,w,hp,hm,m):
    return [(0,1,2,y),(0,1,-2,-1-w),(1,0,2,1),(1,0,-2,-y-w),
      (0,m,1,hp),(0,-m,1,hm),(1,2,0,0),(1,-2,0,0),(1,m,0,0),(1,-m,0,0)]
records=[]
for bits in product((0,1),repeat=4):
    c0=matrix(*bits,0);c1=matrix(*bits,1);witnesses=[]
    for ids in combinations(range(10),4):
        d0=determinant([c0[i] for i in ids]);d1=determinant([c1[i] for i in ids])
        if abs(d0)==1 and d1==d0:witnesses.append({'columns':ids,'constant':d0})
    assert witnesses
    records.append({'bits':bits,'constant_unit_minors':len(witnesses),'witness':witnesses[0]})
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'author_note_sha256':hashlib.sha256((root.parent/'dense-geometry/COMMON-EXTERIOR-CYCLE.md').read_bytes()).hexdigest(),'case_count':16,'witnesses':records,'affine_reason':'Only the second row depends on m, so determinant multilinearity makes the equality at m=0,1 an exact constant-polynomial certificate.','ordinary_proof_review':'Root checked the l-2 actual cycle-path pivots, gain2^(l-1), absence of the cut row from path pivots, lifting retained forest pivots, and single-sink arborescence completion. The required external gain pairs are part of the hypothesis.','full_original_solved':False,'lean_checked_here':False}
(root/'common-exterior-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'cases':16,'minimum_constant_units':min(r['constant_unit_minors'] for r in records),'receipt_sha256':hashlib.sha256((root/'common-exterior-receipt.json').read_bytes()).hexdigest()}))
