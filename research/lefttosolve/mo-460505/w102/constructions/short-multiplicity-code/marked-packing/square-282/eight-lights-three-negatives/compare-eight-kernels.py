"""Compare each original one- and two-dimensional physical kernel with a second coordinate calculation."""
from pathlib import Path
from collections import defaultdict
import json,numpy as np,runpy,hashlib
D=8;pw=3**np.arange(D);V=np.arange(3**D)[:,None]//pw%3
rep=np.minimum(np.arange(len(V)),(-V%3)@pw)
g=runpy.run_path('signed-layout-algebra.py')
models=json.load(open('standard-eight-models.json'))
def rows(name,dim):
 dic=defaultdict(list)
 for line in Path(name).read_text().splitlines():
  v=list(map(int,line.split()));k,m,d,a,b=v[:5]
  if d==dim:dic[k,m].append([a] if d==7 else [a,b])
 return dic
def norms(A,inv,dim):
 if not A:return []
 X=V[np.array(A)];u=X[:,0,:]
 if dim==6:
  v=X[:,1,:];X=np.stack((u,v,(u+v)%3,(u-v)%3),axis=1)
 if inv is not None:X=X@inv%3
 return sorted(map(tuple,np.sort(rep[X@pw],axis=1).tolist()))
final={}
for d,name in [(6,'six'),(7,'seven')]:
 a=rows('eight-kernel-positives.tsv',d);b=rows('eight-secondary-'+name+'-cores.tsv',d);assert set(a)==set(b)
 h=hashlib.sha256();n=0
 for m in models:
  key=m['layout'],m['mask'];M=np.array(m['basis']);inv=g['gauss'](np.column_stack((M,np.eye(D,dtype=int))))[0][:,D:]
  s=norms(a.get(key),None,d);t=norms(b.get(key),inv.T,d);assert s==t and len(s)==len(set(s)),(key,d)
  for r in s:h.update(bytes(key));h.update(np.array(r,dtype='<u2').tobytes())
  n+=len(s)
 final[d]=dict(kernels=n,sha256=h.hexdigest());print(d,n,h.hexdigest())
Path('eight-kernel-agreement.json').write_text(json.dumps(final,separators=(',',':'))+'\n')
