import datetime,hashlib,itertools,json,pathlib
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
root=pathlib.Path(__file__).parent
raw=json.loads((root/'tetra-relations.json').read_text())
types=list(map(tuple,raw['types']));index={v:i for i,v in enumerate(types)}
base=[index[v] for v in [(2,0,0),(0,2,0),(0,0,2)]];base_mask=sum(1<<i for i in base)
extras=[i for i,v in enumerate(types) if sum(map(abs,v))==3 and max(map(abs,v))<3]
assert len(extras)==16
universe=base_mask+sum(1<<i for i in extras)
templates=[]
for r in raw['relations']:
    masks=[m for m in r['face_masks'] if (m & ~universe)==0]
    if masks:templates.append((r['relation'],masks))
def det(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
forbidden=[sum(1<<i for i in tri) for tri in itertools.combinations(extras,3) if abs(det(*(types[i] for i in tri)))==1]
parity={i:sum((types[i][j]%2)<<j for j in range(3)) for i in extras}
counts={'tested':0,'rainbow':0,'no_unit':0,'primitive':0,'enough_relations':0,'full_rank':0};witness=None
for size in range(3,17):
    for chosen in itertools.combinations(extras,size):
        counts['tested']+=1
        if not any(all(types[i][j]!=0 for j in range(3)) for i in chosen):continue
        counts['rainbow']+=1
        mask=base_mask+sum(1<<i for i in chosen)
        if any((f & mask)==f for f in forbidden):continue
        counts['no_unit']+=1
        span={0}
        for i in chosen:span |= {x^parity[i] for x in list(span)}
        if len(span)!=8:continue
        counts['primitive']+=1
        rels=[r for r,masks in templates if any((m & ~mask)==0 for m in masks)]
        if len(rels)<size:continue
        counts['enough_relations']+=1
        projection=sp.Matrix([[r[i] for r in rels] for i in chosen])
        rank=DomainMatrix.from_Matrix(projection).rank()
        if rank!=size:continue
        counts['full_rank']+=1
        ids=base+list(chosen)
        R=sp.Matrix([[r[i] for r in rels] for i in ids])
        S=smith_normal_form(R,domain=ZZ)
        inv=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
        if any(x!=1 for x in inv):continue
        witness={'types':[types[i] for i in ids],'relation_count':len(rels),'rank':rank,'smith_invariants':inv,'relations':[[r[i] for i in ids] for r in rels]};break
    print(json.dumps({'completed_size':size,'counts':counts,'found':witness is not None}),flush=True)
    if witness is not None:break
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'tetra_cache_sha256':hashlib.sha256((root/'tetra-relations.json').read_bytes()).hexdigest(),'scope':'All three even coordinate anchor columns fixed; every additional type is a mixed gain or a three-component rainbow. Exact support search stops at first saturated necessary configuration, if any. This is not an actual simplicial complex or a counterexample.','counts':counts,'witness':witness}
(root/'even-anchor-result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'receipt_sha256':hashlib.sha256((root/'even-anchor-result.json').read_bytes()).hexdigest(),'witness':witness}),flush=True)
