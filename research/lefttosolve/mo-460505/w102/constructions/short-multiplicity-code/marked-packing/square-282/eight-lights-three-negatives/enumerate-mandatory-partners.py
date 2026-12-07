"""Enumerate all possible heavy–mate section lines including every edge at a heavy."""
from pathlib import Path
import itertools as it,json
import numpy as np
from collections import Counter
source=Path('six-flat-partners.py').read_text().split('out=[];tot=Counter()')[0];exec(compile(source,'six-flat-partners.py','exec'))
def all_sets(edges):
 by={h:[k for k,(a,b,p,q) in enumerate(edges) if h in (a,b)] for h in heavy}
 def dfs(level,sel,closed,counts,used):
  if level==len(heavy):yield sorted(sel);return
  h=(16,17,18,12)[level];v=[]
  for k in by[h]:
   if k in sel:continue
   a,b,p,q=edges[k]
   if a in closed or b in closed or p in used or q in used:continue
   if counts[a]<capacity[a] and counts[b]<capacity[b]:v.append(k)
  for n in range(max(0,minimum[h]-counts[h]),min(len(v),capacity[h]-counts[h])+1):
   for chosen in it.combinations(v,n):
    c=counts.copy();u=used.copy();ok=True
    for k in chosen:
     a,b,p,q=edges[k];c[a]+=1;c[b]+=1
     if p in u or q in u or c[a]>capacity[a] or c[b]>capacity[b]:ok=False;break
     u.update((p,q))
    if ok:yield from dfs(level+1,sel|set(chosen),closed|{h},c,u)
 return dfs(0,set(),set(),[0]*19,set())
old=json.load(open('six-flat-partners.json'))
P=[x for x in range(1,729) if q[x]==x];I=(G@G[P].T%3==0).astype(np.int16);total=Counter();passed=[]
for s,oldrow in zip(data,old):
 C=s['core'];fixed={p for B in blocks for i,j in it.combinations(B,2) for p in sec(C[i],C[j])}
 for j,_ in oldrow['passed']:
  V=C+s['section_lifts'][j];F=I[V];E=candidates(V,fixed);still=[]
  left=np.array(w)@F-2-3*sum(F[B].all(0) for B in blocks)-sum(F[h]*F[i] for h,i in single)
  for sol in all_sets(E):
   total['systems']+=1;pp=[E[k][:2] for k in sol]
   if np.any(left<sum(F[a]*F[b] for a,b in pp)):continue
   total['hyperplane']+=1;still.append(pp)
  passed.append(dict(mask=s['mask'],kernel=s['kernel'],section=j,coordinates=V,partner_systems=still))
 print(s['mask'],s['kernel'],total,flush=True)
Path('all-mandatory-partners.json').write_text(json.dumps(passed,separators=(',',':'))+'\n')
with open('affine-partner-systems.txt','w') as of:
 for i,s in enumerate(passed):
  for j,e in enumerate(s['partner_systems']):
   print(i*100000+j,*s['coordinates'],len(e),*(x for row in e for x in row),file=of)
