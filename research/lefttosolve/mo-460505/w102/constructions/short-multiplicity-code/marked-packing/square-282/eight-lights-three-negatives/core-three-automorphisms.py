"""Compute all labelled physical GL transport maps and actual pivot orbits for the three seven-space cores."""
from itertools import permutations,product
from collections import Counter
import runpy,json
import numpy as np
from pathlib import Path
g=runpy.run_path('signed-layout-algebra.py');rows=[r for r in json.load(open('seven-pivot-domains.json')) if r['dimension']==7]
bs=json.load(open('templates-282.json'))[30]['blocks'];where={tuple(b[:2]):i for i,b in enumerate(bs)};pw=3**np.arange(7);V=np.arange(2187)[:,None]//pw%3;rep=np.minimum(np.arange(2187),(-V%3)@pw)
asgn=Counter(p for b in bs for p in b);per=[]
for h in permutations(range(4)):
 m=list(h)+[-1]*9
 for b in bs:
  e=bs[where[tuple(sorted([h[j] for j in b[:2]]))]]
  for t in b[2:]:
   y=next(k for k in e[2:] if asgn[k]==asgn[t])
   if m[t] not in (-1,y):break
   m[t]=y
 if m[12]==12:per.append(m)
sg=np.array(list(product((1,2),repeat=6)));sg=np.column_stack((np.ones(len(sg),dtype=int),sg))
maps=[]
for s,S in enumerate(rows):
 X=V[S['coordinates'][:13]];basis=g['gauss'](X.T)[1];inv=g['gauss'](np.hstack((X[basis],np.eye(7,dtype=int))))[0][:,7:]
 for d,D in enumerate(rows):
  Y=V[D['coordinates'][:13]]
  for perm in per:
   target=Y[perm];wanted=np.array([D['coordinates'][i] for i in perm])
   T=(inv[None,:,:]*sg[:,None,:])@target[basis]%3
   mask=(rep[((X[None,:,:]@T)%3)@pw]==wanted).all(axis=1)
   for t in T[mask]:
    lut=rep[(V@t%3)@pw];assert set(lut[S['negatives']])==set(D['negatives'])
    maps.append((s,d,t.tolist(),lut[S['possible_inside_pivots']].tolist()))
uni={(s,z):(s,z) for s,S in enumerate(rows) for z in S['possible_inside_pivots']}
def find(a):
 while uni[a]!=a:a=uni[a]
 return a
for s,d,t,image in maps:
 for a,b in zip(rows[s]['possible_inside_pivots'],image):
  x,y=find((s,a)),find((d,b))
  if x!=y:uni[max(x,y)]=min(x,y)
orbs={}
for key in uni:orbs.setdefault(find(key),[]).append(key)
print('physical core triples',len(rows),'geometric maps',Counter((s,d) for s,d,t,l in maps),'pivots',len(uni),'orbits',len(orbs),Counter(len(x) for x in orbs.values()))
Path('three-core-projective-orbits.json').write_text(json.dumps(dict(maps=[[s,d,t] for s,d,t,_ in maps],pivot_orbits=list(orbs.values())),separators=(',',':'))+'\n')
with open('three-core-pivot-manifest.txt','w') as f:
 for k in sorted(orbs):print(*k,file=f)
