"""Enumerate the required K-pair witnesses on the four heavy points."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import itertools as it,json
from collections import Counter
g=SourceFileLoader('core','check-seven-cores.py').load_module()
import numpy as np
G=g.V[:729,:6].astype(np.int16);A=((G[:,None,:]+G[None,:,:])%3)@g.powers[:6];q=g.ray[:729];op=g.op[:729]
lo=q[A];hi=lo[:,op]
def sec(a,b):return (int(lo[a,b]),int(hi[a,b]))
data=json.load(open('six-flat-sections.json'));blocks=json.load(open('templates-282.json'))[30]['blocks']
covered={tuple(sorted(r)) for B in blocks for r in it.combinations(B,2)}
jj=[sum(i in B for B in blocks) for i in range(19)];w=[4]*4+[1]*8+[3]+[2]*3+[3]*3
capacity=[3*w[i]-4+jj[i] for i in range(19)];minimum=[max(0,9*w[i]-22-jj[i]) for i in range(19)]
terms=[i for i in range(4,19) if capacity[i]>0]
heavy=[i for i in terms if minimum[i]>0]
assert heavy==[12,16,17,18] and len(terms)==10
single=[(h,i) for h in range(4) for i in range(4,19) if (h,i) not in covered]
def candidates(V,static):
 O=static|{t for h,a in single for t in sec(V[h],V[a])}
 edges=[]
 for a,b in it.combinations(terms,2):
  if (a,b) in covered or (a not in heavy and b not in heavy):continue
  p=sec(V[a],V[b])
  if not O.isdisjoint(p):continue
  edges.append((a,b,*p))
 return edges
def first_model(edges):
 by={i:[k for k,(a,b,p,q) in enumerate(edges) if i in (a,b)] for i in heavy}
 def dfs(sel,discard,counts,used):
  options=[]
  for h in heavy:
   need=minimum[h]-counts[h]
   if need<=0:continue
   viable=[]
   for k in by[h]:
    if k in sel or k in discard:continue
    a,b,p,q=edges[k]
    if counts[a]<capacity[a] and counts[b]<capacity[b] and p not in used and q not in used:viable.append(k)
   if len(viable)<need:return None
   options.append((len(viable)-need,len(viable),need,h,viable))
  if not options:return sorted(sel)
  _,_,need,h,viable=min(options)
  # Once the lower bound is already met, further edges sharing this heavier
  # point can still be chosen later for an as-yet-unsatisfied heavy partner.
  for chosen in it.combinations(viable,need):
   c=counts.copy();u=used.copy();ok=True
   for k in chosen:
    a,b,p,q=edges[k];c[a]+=1;c[b]+=1
    if p in u or q in u or c[a]>capacity[a] or c[b]>capacity[b]:ok=False;break
    u.update((p,q))
   if ok:
    f=dfs(sel|set(chosen),discard,c,u)
    if f is not None:return f
  return None
 return dfs(set(),set(),[0]*19,set())
out=[];tot=Counter()
for row in data:
 C=row['core'];fixed={p for B in blocks for i,j in it.combinations(B,2) for p in sec(C[i],C[j])};passed=[]
 for j,ext in enumerate(row['section_lifts']):
  V=C+ext;E=candidates(V,fixed);sol=first_model(E);tot['tested']+=1
  if sol is not None:
   passed.append([j,[E[k][:2] for k in sol]]);tot['pass']+=1
 print(row['mask'],row['kernel'][0],len(passed),flush=True)
 out.append(dict(mask=row['mask'],kernel=row['kernel'],passed=passed))
Path('six-flat-partners.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(tot)
