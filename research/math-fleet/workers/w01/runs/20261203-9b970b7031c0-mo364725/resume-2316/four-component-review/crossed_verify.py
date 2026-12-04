"""Independent six-row physical reconstruction; no imports from author code."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
import datetime,hashlib,json
root=Path(__file__).parent
author=root.parent/'dense-geometry/four-components/crossed_cut_certificate.json'
ref=json.loads(author.read_text())
base=[(0,0,1,2,1,0),(0,0,1,-2,0,-1),(1,0,0,2,1,0),(1,0,0,-2,0,-1),
      (0,0,2,1,0,0),(0,0,2,-1,0,0),(0,1,2,0,0,0),(0,1,-2,0,0,0),
      (1,0,2,0,0,0),(0,0,0,0,1,0),(0,0,0,0,0,1)]
assert [list(v) for v in base]==ref['base']
def determinant(cols):
    n=len(cols);dp=[0]*(1<<n);dp[0]=1
    for mask in range((1<<n)-1):
        row=mask.bit_count()
        for col in range(n):
            if not(mask>>col&1):dp[mask|1<<col]+=dp[mask]*cols[col][row]*(-1)**((mask>>(col+1)).bit_count())
    return dp[-1]
cofactors={tuple((-1)**(r+5)*determinant([tuple(c[i] for i in range(6) if i!=r) for c in cols]) for r in range(6)) for cols in combinations(base,5)}
atoms={0:(0,0,0,0,0,0),1:(1,0,0,0,0,0),2:(0,1,0,0,0,0),3:(0,0,1,0,0,0),
       4:(0,0,0,1,0,0),5:(0,0,0,1,1,0),6:(0,0,0,1,0,1)}
for k in range(1,7):atoms[-k]=tuple(-x for x in atoms[k])
def normalize(v):
    sign=next((1 if x>0 else -1 for x in v if x),1)
    return tuple(sign*x for x in v),sign
def describe(q):
    signed=(q[0],-q[1],q[2]);live=[(i,x) for i,x in enumerate(signed) if x];groups=defaultdict(list)
    for i,x in live:groups[min(4,abs(x))].append((i,x))
    if len(live)==1 or len(groups)>2 or(len(live)==2 and len(groups)!=1):return None
    source=target=None
    if len(live)==3:
        if len(groups)==1:
            if next(iter(groups)) in (3,4):return None
        else:
            source=next(k for k,g in groups.items() if len(g)==1);target=next(k for k,g in groups.items() if len(g)==2)
            if source in (3,4) and (target not in (3,4) or len({x>0 for i,x in groups[target]})>1):return None
    v,s=normalize(tuple(sum(atoms[x][i] for x in signed) for i in range(6)))
    return {'value':v,'sign':s,'live':live,'groups':groups,'source':source,'target':target}
described={q:describe(q) for q in product(range(-6,7),repeat=3)}
types=sorted({f['value'] for f in described.values() if f and any(f['value']) and all(abs(sum(x*y for x,y in zip(f['value'],c)))!=1 for c in cofactors)})
assert len(types)==37 and [list(v) for v in types]==ref['types']
ids={v:i for i,v in enumerate(types)}
lookup={q:f for q,f in described.items() if f and (not any(f['value']) or f['value'] in ids)}
edges=list(combinations(range(4),2));ei={e:i for i,e in enumerate(edges)}
patterns=[]
for omitted in range(4):
    a,b,c=[i for i in range(4) if i!=omitted];patterns.append(((ei[a,b],ei[a,c],ei[b,c]),(-1)**omitted))
def clusters(fs,central_extra=False):
    parent=list(range(6))
    def find(i):
        while parent[i]!=i:i=parent[i]
        return i
    ordinary=[];crossing=[]
    for positions,orient,f in fs:
        live=f['live'];groups=f['groups'];forced=[]
        if len(live)==2:
            (i,x),(k,y)=live;ordinary.append((positions[i],positions[k],(x>0)==(y>0)))
            if min(4,abs(x))==min(4,abs(y))==4 and abs(x)!=abs(y):crossing.extend((positions[i],positions[k]))
        if len(live)==3:
            if len(groups)==1:
                if next(iter(groups))!=2:forced=next(iter(groups.values()))
            else:
                s,t=f['source'],f['target']
                if s in (3,4) or (s,t) in {(1,3),(2,4),(1,2)}:forced=groups[t]
                if central_extra and (s,t)==(1,4) and all(abs(x)==4 for i,x in groups[t]):forced=groups[t]
            if forced:
                if len({x>0 for i,x in forced})>1:return False
                for i,x in forced[1:]:parent[find(positions[i])]=find(positions[forced[0][0]])
    if crossing:
        for i in crossing[1:]:parent[find(i)]=find(crossing[0])
    links=defaultdict(list)
    for a,b,bad in ordinary:
        aa,bb=sorted((find(a),find(b)))
        if aa==bb and bad:return False
        links[aa,bb].append(bad)
    return not any(len(v)>1 and any(v) for v in links.values())
counts=Counter();relations=defaultdict(set);central_instances=0
central=tuple(ref['central_relation'])
for values in product(range(-6,7),repeat=6):
    fs=[]
    for pos,orient in patterns:
        f=lookup.get(tuple(values[i] for i in pos))
        if f is None:break
        fs.append((pos,orient,f))
    if len(fs)!=4:continue
    counts['all_faces_allowed']+=1
    if not clusters(fs):continue
    counts['passing_clusters']+=1
    r=[0]*len(types);mask=0
    for pos,orient,f in fs:
        if any(f['value']):i=ids[f['value']];mask|=1<<i;r[i]+=orient*f['sign']
    if not any(r):continue
    counts['nonzero_relation_assignments']+=1
    r=normalize(r)[0];relations[r].add(mask)
    if r==central:
        central_instances+=1
        assert not clusters(fs,central_extra=True)
        assert sorted(len(f['live']) for pos,o,f in fs)==[2,2,3,3]
        assert all(all(abs(x)==4 for i,x in f['groups'].get(4,[])) for pos,o,f in fs)
expected={tuple(x['relation']):set(x['face_masks']) for x in ref['relation_and_face_mask_cache']}
assert dict(relations)==expected
def cochain(v):
    a,b,p,j,l,r=v
    if (a,b,p,j)==(0,0,0,2) and (l or r):return 1
    if (a==1 or p==1) and abs(j)==2:return j//2
    return 0
fvals=[cochain(v) for v in types];assert fvals==ref['functional']
bad=[]
for r in relations:
    assert all(sum(x*v[i] for x,v in zip(r,types))==0 for i in range(6))
    if sum(x*f for x,f in zip(r,fvals)):
        if r!=central:assert {v[3] for x,v in zip(r,types) if x and v[1]==1 and abs(v[3])==2}=={-2,2}
        bad.append(r)
assert sorted(bad)==list(map(tuple,ref['nonzero_syndromes']))
zero_basis=[base[i] for i in (4,5,6,8,9,10)]
assert abs(determinant(zero_basis))==4 and all(cochain(v)==0 for v in zero_basis) and cochain(base[0])==1

# Reconstruct both terminal tests without the absent pure-b column.
tables=[]
for isolated in range(4):
    x,y,z,w=[int(i==isolated) for i in range(4)]
    for h in (0,1):
        regional=[(0,1,2,x+y),(0,1,-2,-z-w),(1,0,2,x+z),(1,0,-2,-y-w),(0,2,1,h),(0,-2,1,h)]
        for s in (-1,1):
            cols=regional+[(1,2*s,0,0),(0,0,0,1)]
            good=any(abs(determinant(c))==1 for c in combinations(cols,4))
            tables.append({'kind':'single_cross','isolated':isolated,'h':h,'cross':s,'unit':good})
        for u in (-1,0,1):
            cols=[(a,0,p,j,d) for a,p,j,d in regional]+[(0,1,2,0,0),(0,1,-2,0,0),(1,0,0,0,u),(0,0,0,0,1)]
            good=any(abs(determinant(c))==1 for c in combinations(cols,5))
            tables.append({'kind':'one_pure_source','isolated':isolated,'h':h,'u':u,'unit':good})
assert tables==ref['terminal_minor_tables']
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'author_receipt_sha256':hashlib.sha256(author.read_bytes()).hexdigest(),'physical_assignments':13**6,'counts':dict(counts),'allowed_types':len(types),'relations':len(relations),'actual_face_mask_caches_equal':True,'cochain_nonzero_syndromes':len(bad),'central_instances':central_instances,'all_central_instances_excluded_after_central_pair_lock':True,'other_bad_relations_require_both_cross_gains':True,'independent_zero_basis_determinant':determinant(zero_basis),'terminal_table_cases':len(tables),'terminal_tables_equal':True,'finite_certificate_verified':True,'full_geometry_review':'separate independent agent audit in progress','original_complete':False,'lean_checked':False}
(root/'crossed-receipt.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
