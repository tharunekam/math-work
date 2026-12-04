import datetime,hashlib,itertools,json,pathlib
root=pathlib.Path(__file__).parent
raw=json.loads((root/'tetra-relations.json').read_text());types=list(map(tuple,raw['types']));index={v:i for i,v in enumerate(types)}
labels=[(0,0,0),(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
components=[0,1,1,2,2,3,3]
edges=list(itertools.combinations(range(4),2));ei={e:i for i,e in enumerate(edges)}
faces=[]
for om in range(4):
 a,b,c=[x for x in range(4) if x!=om];faces.append(((-1)**om,[ei[a,b],ei[a,c],ei[b,c]]))
relations={};counts={'labelings':7**6,'anchor_free_and_component_consistent':0,'nonzero_relations':0}
for colors in itertools.product(range(7),repeat=6):
 physical=[];ok=True
 for orient,ids in faces:
  cs=[components[colors[i]] for i in ids if colors[i]]
  if len(cs)==1 or (len(cs)==2 and cs[0]!=cs[1]):ok=False;break
  physical.append((orient,ids))
 if not ok:continue
 counts['anchor_free_and_component_consistent']+=1
 r=[0]*31;mask=0
 for orient,ids in physical:
  v=tuple(labels[colors[ids[0]]][j]-labels[colors[ids[1]]][j]+labels[colors[ids[2]]][j] for j in range(3))
  if not any(v):continue
  s=1 if next(x for x in v if x)>0 else -1;v=tuple(s*x for x in v);i=index[v]
  r[i]+=orient*s;mask|=1<<i
 if not any(r):continue
 counts['nonzero_relations']+=1
 if next(x for x in r if x)<0:r=[-x for x in r]
 assert all(sum(r[i]*types[i][j] for i in range(31))==0 for j in range(3))
 relations.setdefault(tuple(r),set()).add(mask)
out={'checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'types':types,'counts':counts,'scope':'All actual six-edge tetra labels after anchor elimination, with all two-occurrence triangles included in the ordinary graph. No one-occurrence faces and any two-occurrence face stays within a component. Balanced-block locks are not imposed.','relations':[{'relation':r,'face_masks':sorted(ms)} for r,ms in sorted(relations.items())]}
(root/'actual-tetra-relations.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'counts':counts,'relation_vectors':len(relations),'sha256':hashlib.sha256((root/'actual-tetra-relations.json').read_bytes()).hexdigest()}))
