"""Exact necessary support classification with all three even axes present.
This enumerates compressed type supports, not actual complexes.
"""
import datetime,hashlib,itertools,json,pathlib
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
root=pathlib.Path(__file__).parent
raw=json.loads((root/'actual-tetra-relations.json').read_text())
types=list(map(tuple,raw['types']));index={v:i for i,v in enumerate(types)}
base=[index[v] for v in [(2,0,0),(0,2,0),(0,0,2)]]
extras=[i for i,v in enumerate(types) if sum(map(abs,v)) in (1,3)]
local={v:i for i,v in enumerate(extras)}
base_mask=sum(1<<i for i in base)
universe=base_mask|sum(1<<i for i in extras)
N=len(extras)
assert N==22
templates=[]
for r in raw['relations']:
    masks=[m for m in r['face_masks'] if not (m & ~universe)]
    if masks:templates.append((r['relation'],masks))
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
forbidden=[sum(1<<local[i] for i in tri) for tri in itertools.combinations(extras,3) if abs(det(*(types[i] for i in tri)))==1]
parity=[sum((types[i][j]%2)<<j for j in range(3)) for i in extras]
transforms=[]
for perm in itertools.permutations(range(3)):
    for signs in itertools.product((-1,1),repeat=2):
        signs=(1,)+signs
        out=[]
        for i in extras:
            v=tuple(signs[j]*types[i][perm[j]] for j in range(3))
            if next(x for x in v if x)<0:v=tuple(-x for x in v)
            out.append(local[index[v]])
        transforms.append(out)
assert len({tuple(x) for x in transforms})==24
def transformed(mask,tr):
    return sum(1<<tr[i] for i in range(N) if mask>>i&1)
counts={'supports':2**N,'no_unit':0,'primitive':0,'orbits':0,'enough_relations':0,'full_rational_relation_rank':0,'saturated_relation_lattice':0}
survivors=[]
badpair=[[0]*N for _ in range(N)]
for f in forbidden:
    ids=[i for i in range(N) if f>>i&1]
    for i,j,k in itertools.permutations(ids):badpair[i][j]|=1<<k
def independent_masks(chosen,available,mask):
    yield mask
    while available:
        bit=available & -available
        available-=bit
        v=bit.bit_length()-1
        allowed=available
        for u in chosen:allowed &= ~badpair[v][u]
        yield from independent_masks(chosen+[v],allowed,mask|bit)
for mask in independent_masks([], (1<<N)-1, 0):
    counts['no_unit']+=1
    chosen=[i for i in range(N) if mask>>i&1]
    span={0}
    for i in chosen:span|={x^parity[i] for x in list(span)}
    if len(span)!=8:continue
    counts['primitive']+=1
    if any(transformed(mask,tr)<mask for tr in transforms):continue
    counts['orbits']+=1
    ids=base+[extras[i] for i in chosen]
    fullmask=base_mask|sum(1<<extras[i] for i in chosen)
    rels=[r for r,masks in templates if any(m&~fullmask==0 for m in masks)]
    if len(rels)<len(chosen):continue
    counts['enough_relations']+=1
    projection=sp.Matrix([[r[extras[i]] for r in rels] for i in chosen])
    rank=DomainMatrix.from_Matrix(projection).rank()
    if rank!=len(chosen):continue
    counts['full_rational_relation_rank']+=1
    R=sp.Matrix([[r[i] for r in rels] for i in ids])
    S=smith_normal_form(R,domain=ZZ)
    inv=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
    saturated=all(x==1 for x in inv)
    counts['saturated_relation_lattice']+=int(saturated)
    orbit=len({transformed(mask,tr) for tr in transforms})
    survivors.append({'mask':mask,'types':[types[i] for i in ids],'orbit_size':orbit,'relation_count':len(rels),'rank':rank,'smith_invariants':inv,'relations':[[r[i] for i in ids] for r in rels],'rainbow_count':sum(all(types[extras[i]][j] for j in range(3)) for i in chosen)})
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'tetra_cache_sha256':hashlib.sha256((root/'actual-tetra-relations.json').read_bytes()).hexdigest(),'scope':'Exhaustive 4194304 possible supports with all3 pure even axes and any of22 norm-one or norm-three types; no-unit supports enumerated recursively with exact forbidden determinants. 24 signed-coordinate symmetry actions. Necessary algebraic incidence conditions only, not geometric realizability or a counterexample. Actual face masks retained including cancelling types.','counts':counts,'survivors':survivors}
(root/'even-all-classification.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'counts':counts,'survivors':len(survivors),'receipt_sha256':hashlib.sha256((root/'even-all-classification.json').read_bytes()).hexdigest()}),flush=True)
