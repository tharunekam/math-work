"""Exhaust all whole nonpivot planes compatible with each possible K/pivot section."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import json,numpy as np
from collections import Counter
u=SourceFileLoader('u','rank-six-heavy-graphs.py').load_module()
g=SourceFileLoader('g','check-seven-cores.py').load_module()
def tests(src,rec,B):
 C=src['core'];z=rec['pivot'];O=g.check(C,B);Q=u.lo;M=u.hi
 image=np.array([min(g.ray[x],Q[x,z],M[x,z]) for x in range(729)]);oo=set(image[list(O)])
 pairs={tuple(sorted(ij)) for b in B for ij in combinations(b,2)}
 fixed={t for a,b in pairs for t in (Q[C[a],C[b]],M[C[a],C[b]])};known_positive=set(C)
 @lru_cache(None)
 def candidates(xs):
  V=C+list(xs);P=set(V);n=len(V)
  if any(Q[a,b] in P|{z} or M[a,b] in P|{z} for a,b in combinations(V,2)):return []
  owner={}
  for h in range(4):
   for j in range(4,n):
    if (h,j) in pairs:continue
    for p in (Q[V[h],V[j]],M[V[h],V[j]]):owner.setdefault(p,[]).append((h,j))
  results=[]
  for quad in combinations(range(n),4):
   h=tuple(i for i in quad if i<4)
   if len(h)>1:continue
   if any(pair in pairs for pair in combinations(quad,2)):continue
   v=[V[i] for i in quad];T=set(v)
   # A quadrangle is determined by a dependence with four nonzero signs.
   t=set()
   for a in (v[0],g.op[v[0]]):
    for b in (v[1],g.op[v[1]]):
     for c in (v[2],g.op[v[2]]):t.add(g.ray[u.A[u.A[a,b],c]])
   if v[3] not in t:continue
   P0={t for a,b in combinations(v,2) for t in (Q[a,b],M[a,b])}
   if len(P0)!=9 or P0&(P|{z}|fixed):continue
   if any(a not in quad or b not in quad for p in P0 for a,b in owner.get(p,[])):continue
   D=set(image[list(P0)])-oo
   results.append((quad,P0,D))
  return results
 stats=Counter();open_cases=[]
 for d in rec['distributions']:
  loss=set(d['exterior_to_spread']);a=d['number_contained_pivot_hosts'];points=d['optional_heavies']
  for k in range(len(points)+1):
   for xs in combinations(points,k):
    stats['K_cases']+=1
    valid=[r for r in candidates(tuple(sorted(xs))) if r[2]<=loss];need=sum(x==3 for x in src['weights'])+k-a
    if len(valid)<need:stats['too_few']+=1;continue
    passed=None
    for group in combinations(valid,need):
     if any(set(i[0])&set(j[0]) and len(set(i[0])&set(j[0]))>1 or i[1]&j[1] for i,j in combinations(group,2)):continue
     n=len(C)+k
     if any(n-10>9+2*sum(h in t[0] for t in group) for h in range(4)):continue
     passed=[t[0] for t in group];break
    if passed is not None:open_cases.append([a,sorted(loss),xs,passed]);stats['unresolved']+=1
    else:stats['no_joint_collection']+=1
 return dict(kernel=src['kernel'],pivot=z,stats=stats,surviving=open_cases)
src=u.unpack('nine-six-flat-census.json');rs=u.unpack('inside-quotient-candidates.json');L=json.load(open('templates-282.json'));out=[]
for src0,rr in zip([r for r in src if r['inside_pivots']],rs):
 res=tests(src0,rr,L[src0['layout']]['blocks']);out.append(res);print(res['pivot'],res['stats'],flush=True)
Path('internal-pivot-whole-host-census.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
