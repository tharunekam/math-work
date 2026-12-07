"""Exhaust every three-point extension to the forced 19-point intersection."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import itertools as it,json,numpy as np
g=SourceFileLoader('core','check-seven-cores.py').load_module()
G=g.V[:729,:6].astype(np.int16);I=(G@G.T%3==0).astype(np.int16)
A=((G[:,None,:]+G[None,:,:])%3)@g.powers[:6];q=g.ray[:729];op=g.op[:729]
def sec(a,b):return {int(q[A[a,b]]),int(q[A[a,op[b]]])}
points=[x for x in range(1,729) if x==q[x]]
layouts=json.load(open('templates-282.json'));model=json.load(open('seven-pivot-domains.json'));allrows=[]
for r in model:
 if r['dimension']!=6:continue
 C=r['coordinates']; blocks=layouts[r['layout']]['blocks'];neg=r['negatives'];O=g.check(C,blocks)
 assert len(C)==16 and not r['possible_inside_pivots']
 bad=set(C)|O
 for a,b in it.combinations(C,2):bad.update(sec(a,b))
 opts=[];marks={}
 for x in points:
  if x in bad:continue
  occ=[sec(h,x) for h in C[:4]]
  if any(t&O for t in occ):continue
  opts.append(x);marks[x]=occ
 # Rays of one ordinary point shared by two saturated stars of *distinct*
 # maxima force a double, which is already determined.
 def compatible(a,b):
  s=sec(a,b)
  if set(C)&s:return False
  return all(not (marks[a][i]&marks[b][j]) for i in range(4) for j in range(4) if i!=j)
 perm={a:{b for b in opts if b>a and compatible(a,b)} for a in opts}
 triple=[(a,b,c) for a in opts for b in perm[a] for c in perm[a]&perm[b] if c not in sec(a,b)]
 F=I[C][:,points];weights=[4]*4+[1]*8+[3 if x not in neg else 2 for x in C[12:]]
 assert sum(weights)==33
 pairs={tuple(sorted(p)) for B in blocks for p in it.combinations(B,2)}
 baseline=np.array(weights)@F-2-3*sum(F[B].all(0) for B in blocks)-sum(F[h]*F[j] for h in range(4) for j in range(4,16) if (h,j) not in pairs)
 keep=[]
 for start in range(0,len(triple),4000):
  tr=np.array(triple[start:start+4000],dtype=int)
  allowed=np.all(baseline+(3-F[:4].sum(0))*I[tr][:,:,points].sum(1)>=0,axis=1)
  for a,b,c in tr[allowed]:keep.append([int(a),int(b),int(c)])
 print(r['mask'],r['kernel'][0],len(opts),len(triple),len(keep),flush=True)
 allrows.append(dict(layout=r['layout'],mask=r['mask'],kernel=r['kernel'],core=C,eligible_extra_axes=opts,cap_sections=len(triple),section_lifts=keep))
Path('six-flat-sections.json').write_text(json.dumps(allrows,separators=(',',':'))+'\n')
