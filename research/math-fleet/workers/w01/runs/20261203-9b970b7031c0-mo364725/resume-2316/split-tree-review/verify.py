"""Exact independent determinant check for unpivoting one actual tree edge."""
from itertools import combinations,permutations,product
from pathlib import Path
import datetime,hashlib,json
root=Path(__file__).parent
perms=[]
for p in permutations(range(4)):
    inv=sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
    perms.append((p,(-1)**inv))
def determinant(cols):
    return sum(sign*cols[p[0]][0]*cols[p[1]][1]*cols[p[2]][2]*cols[p[3]][3] for p,sign in perms)
witnesses=[]
for y,w,hp,hm in product((0,1),repeat=4):
    x,z=0,1
    columns=[(0,1,2,x+y),(0,1,-2,-z-w),(1,0,2,x+z),(1,0,-2,-y-w),
             (0,2,1,hp),(0,-2,1,hm),(1,2,0,0),(1,-2,0,0)]
    witnesses_here=[]
    for ids in combinations(range(8),4):
        d=determinant([columns[i] for i in ids])
        if abs(d)==1:witnesses_here.append({'columns':ids,'determinant':d})
    assert witnesses_here,(y,w,hp,hm)
    witnesses.append({'bits':[y,w,hp,hm],'matrix_columns':columns,'unit_minor_count':len(witnesses_here),'witness':witnesses_here[0]})
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Independent exact permutation determinant certificate for 16 possibilities of eight columns in the four-row chart after removing one actual satisfied tree edge. No floating point. The original problem is not proved by this finite certificate alone.','cases':16,'minors_per_case':70,'witnesses':witnesses}
(root/'receipt.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'cases':16,'all_have_unit_minor':True,'minimum_unit_minors':min(r['unit_minor_count'] for r in witnesses),'receipt_sha256':hashlib.sha256((root/'receipt.json').read_bytes()).hexdigest()}))
