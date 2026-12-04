"""All three-component no-unit supports under universally locked repeated groups."""
import datetime,hashlib,itertools,json,math,pathlib
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix
root=pathlib.Path(__file__).parent
raw=json.loads((root/'locked-rainbow-relations.json').read_text())
alltypes=list(map(tuple,raw['types']))
ids=[i for i,v in enumerate(alltypes) if sum(map(abs,v))==3 or (sum(map(abs,v))==2 and max(map(abs,v))==2)]
types=[alltypes[i] for i in ids];index={v:i for i,v in enumerate(types)};local={v:i for i,v in enumerate(ids)}
N=len(types);assert N==22
universe=sum(1<<i for i in ids)
templates=[]
for r in raw['relations']:
    masks=[sum(1<<local[i] for i in ids if mask>>i&1) for mask in r['face_masks'] if not mask&~universe]
    if masks:templates.append(([r['relation'][i] for i in ids],masks))
def det(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
triples=[(i,j,k,abs(det(types[i],types[j],types[k]))) for i,j,k in itertools.combinations(range(N),3)]
forbidden=[(i,j,k) for i,j,k,d in triples if d==1]
badpair=[[0]*N for _ in range(N)]
for tri in forbidden:
    for i,j,k in itertools.permutations(tri):badpair[i][j]|=1<<k
parity=[sum((v[j]%2)<<j for j in range(3)) for v in types]
transforms=[]
for perm in itertools.permutations(range(3)):
    for sign in itertools.product((-1,1),repeat=2):
        sign=(1,)+sign;tr=[]
        for v in types:
            w=tuple(sign[j]*v[perm[j]] for j in range(3))
            if next(x for x in w if x)<0:w=tuple(-x for x in w)
            tr.append(index[w])
        tables=[]
        for start,size in [(0,8),(8,7),(15,7)]:
            table=[0]*(1<<size)
            for m in range(1,1<<size):
                bit=m&-m;table[m]=table[m-bit]|(1<<tr[start+bit.bit_length()-1])
            tables.append(table)
        transforms.append(tables)
def transformed(m,t):return t[0][m&255]|t[1][(m>>8)&127]|t[2][m>>15]
def independent_masks(chosen,available,mask):
    yield mask
    while available:
        bit=available&-available;available-=bit;v=bit.bit_length()-1;allowed=available
        for u in chosen:allowed&=~badpair[v][u]
        yield from independent_masks(chosen+[v],allowed,mask|bit)
counts={'possible_supports':1<<N,'no_unit_supports':0,'binary_surjective':0,'signed_orbits':0,'primitive_orbits':0,'enough_relations':0,'full_rational_relation_rank':0,'saturated_relation_lattice':0}
survivors=[]
for mask in independent_masks([], (1<<N)-1,0):
    counts['no_unit_supports']+=1
    chosen=[i for i in range(N) if mask>>i&1];span={0}
    for i in chosen:span|={x^parity[i] for x in list(span)}
    if len(span)!=8:continue
    counts['binary_surjective']+=1
    if any(transformed(mask,tr)<mask for tr in transforms):continue
    counts['signed_orbits']+=1
    gcd=0
    for i,j,k,d in triples:
        if mask>>i&1 and mask>>j&1 and mask>>k&1:
            gcd=math.gcd(gcd,d)
            if gcd==1:break
    if gcd!=1:continue
    counts['primitive_orbits']+=1
    rels=[r for r,masks in templates if any(m&~mask==0 for m in masks)]
    need=len(chosen)-3
    if len(rels)<need:continue
    counts['enough_relations']+=1
    R=sp.Matrix([[r[i] for r in rels] for i in chosen]) if rels else sp.zeros(len(chosen),0)
    rank=DomainMatrix.from_Matrix(R).rank()
    if rank!=need:continue
    counts['full_rational_relation_rank']+=1
    S=smith_normal_form(R,domain=ZZ);inv=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
    saturated=all(x==1 for x in inv);counts['saturated_relation_lattice']+=int(saturated)
    survivors.append({'mask':mask,'types':[types[i] for i in chosen],'orbit_size':len({transformed(mask,tr) for tr in transforms}),'relation_count':len(rels),'rank':rank,'smith_invariants':inv,'relations':[[r[i] for i in chosen] for r in rels],'even_axes':sum(sum(map(abs,types[i]))==2 for i in chosen)})
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'tetra_cache_sha256':hashlib.sha256((root/'locked-rainbow-relations.json').read_bytes()).hexdigest(),'scope':'All 2^22 supports of norm-three types and optional pure-even axes. Pure units have already been separately shown sufficient for integral completion in a three-component chart; their universal absence locks every repeated group in every signing. This exact support sieve uses only necessary local actual tetrahedron conditions. It is not a counterexample or a proof for unlimited components.','counts':counts,'survivors':survivors}
(root/'all-locked-classification.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'counts':counts,'survivors':len(survivors),'receipt_sha256':hashlib.sha256((root/'all-locked-classification.json').read_bytes()).hexdigest()}),flush=True)
