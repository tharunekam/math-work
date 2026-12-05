import hashlib,urllib.request,itertools,json
from collections import Counter
from functools import lru_cache
n=18;url='http://abel.math.umu.se/~klasm/Data/hypergraphs/coveringdesign/covdes-n=18-k=15-t=14'
with urllib.request.urlopen(url,timeout=25) as f:raw=f.read()
U=set(range(n));T=set(itertools.combinations(range(n),3));pairs=list(itertools.combinations(range(n),2))
families=[]
for a in raw.decode().split('---'):
 if not a.strip():continue
 missing={tuple(sorted(U-{int(v)-1 for v in line.split()})) for line in a.splitlines() if line.strip()}
 H=T-missing
 assert len(H)==486 and all(len(t)==3 for t in missing)
 assert all(any(t in missing for t in itertools.combinations(q,3)) for q in itertools.combinations(range(n),4))
 deg=[sum(i in t for t in H) for i in range(n)];assert set(deg)=={81}
 cd={q:sum(q[0] in t and q[1] in t for t in H) for q in pairs}
 patterns=[(i,j) for i in range(n) for j in range(i,n) if all(d <= 10+(i in q)+(j in q) for q,d in cd.items())]
 high=[q for q in pairs if cd[q]>=11]
 matching=next((c for c in itertools.combinations(high,3) if len(set(sum(c,())))==6),None)
 adj=[0]*n
 for u,v in high:adj[u]|=1<<v;adj[v]|=1<<u
 @lru_cache(None)
 def pm(active):
  if not active:return ()
  opts={i:(adj[i]&active) for i in range(n) if active>>i&1}
  i=min(opts,key=lambda i:opts[i].bit_count())
  for j in range(n):
   if opts[i]>>j&1:
    w=pm(active^((1<<i)|(1<<j)))
    if w is not None:return (tuple(sorted((i,j))),)+w
  return None
 index={w:i for i,w in enumerate(pairs)}
 certificates=[]
 for q in high:
  v=pm(((1<<n)-1)^((1<<q[0])|(1<<q[1])))
  if v is None:continue
  full=(q,)+v
  assert sorted(x for e in full for x in e)==list(range(n)) and all(cd[e]==11 for e in full)
  certificates.append({'edge_index':index[q],'perfect_matching_indices':[index[e] for e in full]})
 assert len(certificates)>=64
 families.append({'forbidden_covered_heavy_pairs':len(certificates),'permitted_pairs_upper':153-len(certificates),'matching_witnesses':certificates,'old_mask':str(sum(1<<i for i,t in enumerate(sorted(T)) if t in H)),'row':len(families),'codegree_histogram':dict(Counter(cd.values())),'eligible_excess_patterns':len(patterns),'three_disjoint_heavy_pairs':matching})
print(json.dumps({'url':url,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'rows':families}))
