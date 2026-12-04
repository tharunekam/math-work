import collections,datetime,hashlib,itertools,json,math,pathlib
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

root=pathlib.Path(__file__).parent
types=sorted({(a,b) for a in range(4) for b in range(-3,4) if 0<abs(a)+abs(b)<=3 and (a>0 or b>0)})
assert len(types)==12
index={v:i for i,v in enumerate(types)}
edges=list(itertools.combinations(range(4),2));edge_index={e:i for i,e in enumerate(edges)}
labels=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
relations={}
tetra_count=0
for coloring in itertools.product(labels,repeat=6):
    tetra_count+=1
    relation=[0]*12
    face_mask=0
    for omitted in range(4):
        a,b,c=[v for v in range(4) if v!=omitted]
        ab,ac,bc=[coloring[edge_index[e]] for e in [(a,b),(a,c),(b,c)]]
        x,y=(ab[j]-ac[j]+bc[j] for j in range(2))
        if (x,y)==(0,0):continue
        sign=1 if x>0 or (x==0 and y>0) else -1
        v=(sign*x,sign*y)
        relation[index[v]]+=((-1)**omitted)*sign
        face_mask |= 1 << index[v]
    relation=tuple(relation)
    assert all(sum(relation[i]*types[i][j] for i in range(12))==0 for j in range(2))
    if not any(relation):continue
    s=next(x for x in relation if x)
    if s<0:relation=tuple(-x for x in relation)
    relations.setdefault(relation,{})[face_mask]=coloring

def det(a,b):return a[0]*b[1]-a[1]*b[0]

primitive_nonunit=[];survivors=[]
for mask in range(1,1<<12):
    ids=[i for i in range(12) if (mask>>i)&1]
    minors=[abs(det(types[i],types[j])) for i,j in itertools.combinations(ids,2)]
    if not minors or 1 in minors or math.gcd(*minors)!=1:continue
    primitive_nonunit.append(mask)
    rels=[r for r,occurrences in relations.items() if any((face_mask & ~mask)==0 for face_mask in occurrences)]
    mat=sp.Matrix([[r[i] for r in rels] for i in ids]) if rels else sp.zeros(len(ids),0)
    rank=mat.rank()
    if rank!=len(ids)-2:continue
    snf=smith_normal_form(mat,domain=ZZ)
    diagonals=[abs(int(snf[i,i])) for i in range(min(snf.shape)) if snf[i,i]]
    survivors.append({'types':[types[i] for i in ids],'type_indices':ids,'relation_rank':rank,'relation_count':len(rels),'nonzero_smith_invariants':diagonals,'saturated':all(d==1 for d in diagonals),'relations':[[r[i] for i in ids] for r in rels],'witness_edge_labels':[next(coloring for face_mask,coloring in relations[r].items() if (face_mask & ~mask)==0) for r in rels]})

expected={(0,2),(1,-2),(1,2),(2,-1),(2,0),(2,1)}
assert len(survivors)==1,survivors
assert set(map(tuple,survivors[0]['types']))==expected
assert survivors[0]['saturated']
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'method':'Independent exhaustive classification of actual six-edge labelings and all 12-type supports; exact SymPy rational ranks and integer Smith forms. All actual face types must belong to a tested support, including types whose net relation coefficient cancels.','script_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'types':types,'actual_tetra_labelings':tetra_count,'distinct_nonzero_projected_relations':len(relations),'primitive_nonunit_supports':len(primitive_nonunit),'survivors':survivors,'scope':'Necessary finite condition after a selected signed-graph pivot chart; not a classification of actual complexes or all global minors. Original MO problem remains open.'}
(root/'verification.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'actual_tetra_labelings':tetra_count,'projected_relations':len(relations),'primitive_nonunit_supports':len(primitive_nonunit),'survivors':len(survivors),'surviving_types':survivors[0]['types'],'saturated':survivors[0]['saturated'],'source_sha256':out['script_sha256'],'receipt_sha256':hashlib.sha256((root/'verification.json').read_bytes()).hexdigest()}))
