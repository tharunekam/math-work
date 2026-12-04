import datetime,hashlib,itertools,json,math,pathlib
import numpy as np
import sympy as sp
from scipy.optimize import Bounds,LinearConstraint,milp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

root=pathlib.Path(__file__).parent
def normalized(v):
    if not any(v):return None,0
    sign=1 if next(a for a in v if a)>0 else -1
    return tuple(sign*a for a in v),sign
types=sorted({normalized(v)[0] for v in itertools.product(range(-3,4),repeat=3) if 0<sum(map(abs,v))<=3})
assert len(types)==31
idx={v:i for i,v in enumerate(types)}
def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
triples=[(i,j,k,abs(det(types[i],types[j],types[k]))) for i,j,k in itertools.combinations(range(31),3)]
forbidden=[(i,j,k) for i,j,k,d in triples if d==1]
cache=root/'tetra-relations.json'
if cache.exists():
    saved=json.loads(cache.read_text());assert saved['types']==[list(v) for v in types]
    relations={tuple(r['relation']):set(r['face_masks']) for r in saved['relations']}
else:
    labels=[(0,0,0),(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    edges=list(itertools.combinations(range(4),2));ei={e:i for i,e in enumerate(edges)}
    face_edges=[]
    for omitted in range(4):
        a,b,c=[v for v in range(4) if v!=omitted]
        face_edges.append(((-1)**omitted,ei[a,b],ei[a,c],ei[b,c]))
    relations={}
    for coloring in itertools.product(labels,repeat=6):
        r=[0]*31;face_mask=0
        for orient,ab,ac,bc in face_edges:
            vector=tuple(coloring[ab][j]-coloring[ac][j]+coloring[bc][j] for j in range(3))
            v,sgn=normalized(vector)
            if v is None:continue
            i=idx[v];r[i]+=orient*sgn;face_mask |= 1<<i
        if not any(r):continue
        assert all(sum(r[i]*types[i][j] for i in range(31))==0 for j in range(3))
        if next(a for a in r if a)<0:r=[-a for a in r]
        relations.setdefault(tuple(r),set()).add(face_mask)
    cache.write_text(json.dumps({'types':types,'labelings':7**6,'relations':[{'relation':r,'face_masks':sorted(masks)} for r,masks in sorted(relations.items())]},indent=2)+'\n')

permutations=set()
for perm in itertools.permutations(range(3)):
    for signs in itertools.product([-1,1],repeat=3):
        permutations.add(tuple(idx[normalized(tuple(signs[j]*v[perm[j]] for j in range(3)))[0]] for v in types))
def orbit(mask):
    return {sum(1<<p[i] for i in range(31) if (mask>>i)&1) for p in permutations}

rows=[];upper=[]
for triple in forbidden:
    row=np.zeros(31)
    for i in triple:row[i]=1
    rows.append(row);upper.append(2)
history=[];witness=None;cut_masks=set()
print(json.dumps({'phase':'prepared','types':31,'tetra_labelings':7**6,'relation_vectors':len(relations),'forbidden_unit_triples':len(forbidden),'coordinate_symmetries':len(permutations)}),flush=True)
for iteration in range(100):
    result=milp(c=-np.ones(31),integrality=np.ones(31),bounds=Bounds(np.zeros(31),np.ones(31)),constraints=LinearConstraint(np.array(rows),np.full(len(rows),-np.inf),np.array(upper)),options={'time_limit':15.0,'mip_rel_gap':0.0})
    if result.x is None:
        history.append({'iteration':iteration,'solver_status':int(result.status),'message':str(result.message)});break
    assert np.max(np.abs(result.x-np.round(result.x)))<1e-6
    ids=[i for i,x in enumerate(result.x) if x>0.5];mask=sum(1<<i for i in ids)
    assert all(not (all((mask>>i)&1 for i in tri)) for tri in forbidden)
    minors=[d for i,j,k,d in triples if (mask>>i)&1 and (mask>>j)&1 and (mask>>k)&1]
    gcd=math.gcd(*minors) if minors else 0
    record={'iteration':iteration,'solver_status':int(result.status),'size':len(ids),'types':[types[i] for i in ids],'gcd_minors':gcd}
    if gcd==1:
        rels=[r for r,masks in relations.items() if any((face_mask & ~mask)==0 for face_mask in masks)]
        R=sp.Matrix([[r[i] for r in rels] for i in ids]) if rels else sp.zeros(len(ids),0)
        record['relation_count']=len(rels);record['relation_rank']=R.rank();record['needed_rank']=len(ids)-3
        if record['relation_rank']==record['needed_rank']:
            S=smith_normal_form(R,domain=ZZ)
            invariants=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
            record['smith_invariants']=invariants;record['saturated']=all(x==1 for x in invariants)
            if record['saturated']:
                witness=dict(record,relation_vectors=[[r[i] for i in ids] for r in rels]);history.append(record);break
    history.append(record)
    for m in orbit(mask):
        if m in cut_masks:continue
        cut_masks.add(m)
        if gcd!=1:
            row=np.array([0 if (m>>i)&1 else -1 for i in range(31)])
            rows.append(row);upper.append(-1)
        else:
            row=np.array([1 if (m>>i)&1 else -1 for i in range(31)])
            rows.append(row);upper.append(m.bit_count()-1)
    if iteration%5==0:print(json.dumps({k:v for k,v in record.items() if k!='types'}),flush=True)
    (root/'progress.json').write_text(json.dumps({'history':history,'cuts':len(cut_masks)},indent=2)+'\n')

out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'tetra_cache_sha256':hashlib.sha256(cache.read_bytes()).hexdigest(),'scope':'Bounded mixed-integer search for a necessary three-component residual configuration. Every candidate is checked with exact integer determinants and exact relation rank/Smith forms. It is not a census of complexes, a full support classification or an original-problem counterexample.','history':history,'witness':witness}
(root/'result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'phase':'finished','iterations':len(history),'witness':witness,'receipt_sha256':hashlib.sha256((root/'result.json').read_bytes()).hexdigest()}),flush=True)
