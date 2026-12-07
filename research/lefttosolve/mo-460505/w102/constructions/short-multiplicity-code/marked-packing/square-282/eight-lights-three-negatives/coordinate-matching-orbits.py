"""Group completed K-section matching problems only by explicit ternary coordinate maps."""
from pathlib import Path
from itertools import permutations,product
import numpy as np,json,sys,runpy
from functools import lru_cache
from collections import Counter,defaultdict
g=runpy.run_path('signed-layout-algebra.py');gg=runpy.run_path('rank-six-heavy-graphs.py')
G=gg['G'];powers=gg['powers'];rep=gg['rep'];L=json.load(open('templates-282.json'))
signs=np.array([(1,*v) for v in product((1,2),repeat=5)],dtype=np.int16)
def matrices(C):
 C=np.array(C);matrices=[];seen=set()
 # A fixed six-frame from the individual core guarantees this is a real
 # projective transformation. Different sign choices allow projective columns.
 for p in [(0,1,2,3),(3,2,1,0)]:
  order=list(p)+list(range(4,len(C)))
  ids=[order[x] for x in g['gauss'](G[C[order]].T)[1]];assert len(ids)==6
  basis=G[C[ids]];inv=g['gauss'](np.column_stack((basis,np.eye(6,dtype=int))))[0][:,6:]
  for s in signs:
   T=inv*s;code=T.tobytes()
   if code not in seen:matrices.append(T);seen.add(code)
 return np.array(matrices)
def run(prefix):
 data=gg['unpack'](prefix+'-six-flat-census.json');parts=gg['unpack'](prefix+'-six-flat-heavy.json');entries=[];rows=[]
 for src,rr in zip(data,parts):
  if not rr['sections']:continue
  C=src['core'];w=src['weights']+[3]*(19-len(C));B=L[src['layout']]['blocks'];T=matrices(C)
  loc=np.array([i for wt in (4,1,2,3) for i,v in enumerate(w) if v==wt]);assert len(loc)==19
  ends=np.cumsum([0,4,8,3,4])
  for ks in rr['sections']:
   V=np.array(C+src['kept'][ks['index']]);Y=rep[(((G[V][None,:,:]@T)%3)@powers)]
   P=np.vstack([np.sort(Y[:,loc[a:b]],axis=1).T for a,b in zip(ends,ends[1:])]).T
   codes=[]
   for j,R in enumerate(Y):
    bb=sorted(tuple(sorted(R[b])) for b in B)
    codes.append((tuple(P[j]),tuple(bb)))
   best=min(codes);trans=[i for i,s in enumerate(codes) if s==best]
   for ei,e in enumerate(ks['graphs']):
    keys=[tuple(sorted(tuple(sorted(Y[j,uv])) for uv in e)) for j in trans];k=min(range(len(keys)),key=keys.__getitem__)
    j=trans[k];key=(*best,keys[k]);entries.append((key,j,T[j],src['layout'],src['mask'],src['kernel'],ks['index'],ei,V.tolist(),B,e,w))
 print(prefix,len(entries),flush=True)
 by=defaultdict(list)
 for i,r in enumerate(entries):by[r[0]].append(i)
 groups=[]
 for group in by.values():
  a=entries[group[0]];neg=np.array(a[2]);inv=g['gauss'](np.column_stack((neg,np.eye(6,dtype=int))))[0][:,6:];image=[]
  for i in group:
   member=entries[i];U=(member[2]@inv%3).astype(int)
   x=rep[((G[member[8]]@U)%3)@powers];orig=member[8]
   target=a[8];assert len(set(x))==len(target)==19
   for w in range(1,5):assert set(x[j] for j,v in enumerate(member[11]) if v==w)==set(target[j] for j,v in enumerate(a[11]) if v==w)
   assert {tuple(sorted(x[b])) for b in member[9]}=={tuple(sorted(target[k] for k in b)) for b in a[9]}
   assert {tuple(sorted(x[b])) for b in member[10]}=={tuple(sorted(target[k] for k in b)) for b in a[10]}
   image.append(dict(id=i,basis=U.tolist()))
  groups.append(dict(representative=group[0],images=image))
 print(prefix,'physical orbits',len(groups),'sizes',Counter(len(r['images']) for r in groups),flush=True)
 Path(prefix+'-matching-orbits.json').write_text(json.dumps(groups,separators=(',',':'))+'\n')
 inp={int(l.split()[0]):l for l in Path(prefix+'-matching-input.txt').read_text().splitlines()}
 Path(prefix+'-matching-representatives.txt').write_text(''.join(inp[r['representative']]+'\n' for r in groups))
if __name__=='__main__':run(sys.argv[1])
