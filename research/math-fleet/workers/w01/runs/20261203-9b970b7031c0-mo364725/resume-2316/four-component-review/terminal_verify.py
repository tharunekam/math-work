"""Independent reconstruction of the physical terminal-cut cochain certificate."""
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from pathlib import Path
import datetime,hashlib,json
root=Path(__file__).parent
author=root.parent/'dense-geometry/four-components/terminal_cochain_certificate.json'
reference=json.loads(author.read_text())
base=[(0,0,1,2,1),(0,0,1,-2,0),(1,0,0,2,1),(1,0,0,-2,0),
      (0,0,2,1,0),(0,0,2,-1,0),(0,1,2,0,0),(0,1,-2,0,0),
      (1,0,0,0,-1),(0,1,0,0,0),(0,0,0,0,1),(0,0,2,0,0)]
assert list(map(list,base))==reference['mandatory']
def sgn(x):return 1 if x>0 else -1
def norm(v):
    s=next((sgn(x) for x in v if x),1)
    return tuple(s*x for x in v),s
def det(columns):
    n=len(columns)
    return sum((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))*
      product_value([columns[p[i]][i] for i in range(n)]) for p in permutations(range(n)))
def product_value(xs):
    out=1
    for x in xs:out*=x
    return out
cofactors=set()
for cols in combinations(base,4):
    cofactors.add(tuple((-1)**r*det([tuple(c[i] for i in range(5) if i!=r) for c in cols]) for r in range(5)))
atoms={0:(0,0,0,0,0),1:(1,0,0,0,0),2:(0,1,0,0,0),3:(0,0,1,0,0),4:(0,0,0,1,0),5:(0,0,0,1,1)}
for i in range(1,6):atoms[-i]=tuple(-x for x in atoms[i])
def describe(q):
    signed=(q[0],-q[1],q[2]);live=[(i,x) for i,x in enumerate(signed) if x]
    groups=defaultdict(list)
    for i,x in live:groups[min(abs(x),4)].append((i,x))
    if len(live)==1 or len(groups)>2 or (len(live)==2 and len(groups)!=1):return None
    arc=None;forced=[]
    if len(live)==3:
        if len(groups)==1:
            k=next(iter(groups))
            if k in (3,4):return None
            forced=groups[k]
        else:
            singleton=next(k for k,g in groups.items() if len(g)==1)
            repeated=next(k for k,g in groups.items() if len(g)==2)
            arc=(singleton,repeated)
            if arc not in {(1,4),(2,3),(3,4),(4,3),(1,2),(2,1)}:return None
            if singleton in (3,4):forced=groups[repeated]
            if singleton in (3,4) and len({sgn(x) for i,x in forced})!=1:return None
    val=tuple(sum(atoms[x][i] for x in signed) for i in range(5));v,s=norm(val)
    return {'value':v,'sign':s,'arc':arc,'forced':forced,'live':live,'groups':groups}
faces={q:describe(q) for q in product(range(-5,6),repeat=3)}
compatible={f['value'] for f in faces.values() if f is not None and all(abs(sum(v*w for v,w in zip(f['value'],c)))!=1 for c in cofactors)}
assert all(f['value'] not in compatible for f in faces.values() if f and f['arc']==(1,2))
types=sorted(v for v in compatible if any(v) and not(v[0] and v[1]));assert len(types)==23
assert [list(v) for v in types]==reference['types']
ids={v:i for i,v in enumerate(types)}
lookup={q:f for q,f in faces.items() if f is not None and f['arc'] not in {(1,2),(2,1)} and (not any(f['value']) or f['value'] in ids)}
edges=list(combinations(range(4),2));ei={e:i for i,e in enumerate(edges)}
patterns=[]
for omitted in range(4):
    a,b,c=[i for i in range(4) if i!=omitted]
    patterns.append(((ei[a,b],ei[a,c],ei[b,c]),(-1)**omitted))
counts=Counter();relations=defaultdict(set);forbidden_instances=0
for edge_values in product(range(-5,6),repeat=6):
    fs=[]
    for positions,orient in patterns:
        f=lookup.get(tuple(edge_values[k] for k in positions))
        if f is None:break
        fs.append((positions,orient,f))
    if len(fs)!=4:continue
    counts['all_faces_allowed']+=1
    parent=list(range(6))
    def find(i):
        while parent[i]!=i:i=parent[i]
        return i
    bad=False;ordinary=[]
    for positions,orient,f in fs:
        g=f['forced']
        if g and len({sgn(x) for i,x in g})>1:bad=True;break
        if g:
            for i,x in g[1:]:parent[find(positions[i])]=find(positions[g[0][0]])
        if len(f['live'])==2:
            (i,x),(j,y)=f['live'];ordinary.append((positions[i],positions[j],sgn(x)==sgn(y)))
    if bad:continue
    bridges=defaultdict(list)
    for a,b,unsatisfied in ordinary:
        aa,bb=sorted((find(a),find(b)))
        if aa==bb and unsatisfied:bad=True;break
        bridges[aa,bb].append(unsatisfied)
    if bad or any(len(v)>1 and any(v) for v in bridges.values()):continue
    counts['all_local_tests']+=1
    r=[0]*23;mask=0
    for positions,orient,f in fs:
        if any(f['value']):
            i=ids[f['value']];mask|=1<<i;r[i]+=orient*f['sign']
    if not any(r):continue
    counts['nonzero_relation_assignments']+=1
    rr=norm(r)[0];relations[rr].add(mask)
    if rr==tuple(reference['forbidden_relation']):
        forbidden_instances+=1
        assert all(len(f['live'])==2 and set(f['groups'])=={4} for pos,o,f in fs)
        graph=[tuple(pos[i] for i,x in f['live']) for pos,o,f in fs]
        degrees=Counter(x for e in graph for x in e)
        assert len(degrees)==4 and set(degrees.values())=={2}
        assert len({tuple(sorted(e)) for e in graph})==4
        assert sum(abs(f['value'][3])==2 for pos,o,f in fs)==2
        assert sum(f['value']==(0,0,0,0,1) for pos,o,f in fs)==2
expected={tuple(x['relation']):set(x['face_masks']) for x in reference['full_relation_and_face_mask_cache']}
assert dict(relations)==expected
def F(v):
    a,b,p,j,d=v
    if v==(0,0,0,2,2) or (a==1 and j==2) or v in {(2,0,0,0,0),(3,0,0,0,0)}:return 2
    if p==1 and abs(j)==2:return j//2
    return 0
values=[F(v) for v in types];assert values==reference['functional']
bad_relations=[]
for r in relations:
    assert all(sum(x*v[i] for x,v in zip(r,types))==0 for i in range(5))
    if sum(x*f for x,f in zip(r,values)):bad_relations.append(r)
assert bad_relations==[tuple(reference['forbidden_relation'])]
zero_basis=[(0,0,0,0,1),(0,1,0,0,0),(0,0,2,1,0),(0,0,2,-1,0),(1,0,0,0,-1)]
assert abs(det(zero_basis))==4 and all(F(v)==0 for v in zero_basis) and F(base[0])==1
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'author_receipt_sha256':hashlib.sha256(author.read_bytes()).hexdigest(),'physical_assignments':11**6,'counts':dict(counts),'allowed_types':23,'relations':len(relations),'face_mask_caches_equal':True,'forbidden_instances':forbidden_instances,'forbidden_instances_all_actual_ordinary_four_cycles':True,'nonzero_cochain_syndromes':1,'zero_cochain_basis_determinant':det(zero_basis),'finite_certificate_verified':True,'original_complete':False,'lean_checked':False}
(root/'terminal-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
