"""All actual local relations under global absence of a pure unit in every signing."""
import hashlib,itertools,json,pathlib
root=pathlib.Path(__file__).parent
raw=json.loads((root/'tetra-relations.json').read_text());types=list(map(tuple,raw['types']));index={v:i for i,v in enumerate(types)}
edges=list(itertools.combinations(range(4),2));ei={e:i for i,e in enumerate(edges)}
faces=[]
for om in range(4):
 a,b,c=[x for x in range(4) if x!=om];faces.append(((-1)**om,[(ei[a,b],1),(ei[a,c],-1),(ei[b,c],1)]))
relations={};counts={'physical_labelings':7**6,'face_conditions':0,'balanced_group_conditions':0,'nonzero_relations':0}
for labels in itertools.product(range(-3,4),repeat=6):
 parent=list(range(6))
 def find(x):
  while parent[x]!=x:x=parent[x]
  return x
 def union(x,y):parent[find(x)]=find(y)
 ordinary=[];r=[0]*31;mask=0;ok=True
 for orient,terms in faces:
  live=[(i,s*labels[i]) for i,s in terms if labels[i]]
  groups={j:[(i,1 if c>0 else -1) for i,c in live if abs(c)==j] for j in {abs(c) for i,c in live}}
  if len(live)==1 or (len(live)==2 and len(groups)!=1):ok=False;break
  if len(live)==2:ordinary.append((live[0][0],live[1][0],live[0][1]+live[1][1]!=0))
  if len(live)==3:
   for group in groups.values():
    if len(group)>=2:
     if len({s for i,s in group})!=1:ok=False;break
     for i,s in group[1:]:union(group[0][0],i)
   if not ok:break
  v=tuple(sum((1 if c>0 else -1) for i,c in live if abs(c)==j) for j in (1,2,3))
  if any(v):
   sign=1 if next(x for x in v if x)>0 else -1;v=tuple(sign*x for x in v);i=index[v];r[i]+=orient*sign;mask|=1<<i
 if not ok:continue
 counts['face_conditions']+=1
 seen={}
 for a,b,bad in ordinary:
  pair=tuple(sorted((find(a),find(b))))
  if (pair[0]==pair[1] and bad) or (pair in seen and (bad or seen[pair])):ok=False;break
  seen[pair]=bad
 if not ok:continue
 counts['balanced_group_conditions']+=1
 if not any(r):continue
 counts['nonzero_relations']+=1
 if next(x for x in r if x)<0:r=[-x for x in r]
 assert all(sum(r[i]*types[i][j] for i in range(31))==0 for j in range(3))
 relations.setdefault(tuple(r),set()).add(mask)
out={'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),'types':types,'counts':counts,'scope':'No physical single-occurrence faces or two-occurrence faces crossing components. Every repeated group in a three-occurrence face is coherently aligned and lies in one balanced cluster, under the hypothesis no pure unit can occur on any connected satisfied signing. Rainbow faces allowed. Original physical nodes used for ordinary-edge tests.','relations':[{'relation':r,'face_masks':sorted(ms)} for r,ms in sorted(relations.items())]}
(root/'locked-rainbow-relations.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'counts':counts,'relation_vectors':len(relations),'sha256':hashlib.sha256((root/'locked-rainbow-relations.json').read_bytes()).hexdigest()}))
