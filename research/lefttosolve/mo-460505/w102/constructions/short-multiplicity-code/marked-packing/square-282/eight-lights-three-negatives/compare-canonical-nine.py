"""Return every standard-form two-kernel to the original nine-dimensional point coordinates."""
import itertools,json,runpy,hashlib,sys
from pathlib import Path
from collections import defaultdict
import numpy as np
gauss=runpy.run_path('signed-layout-algebra.py')['gauss']
data=json.load(open('standard-nine-models.json'));pw=3**np.arange(9);V=(np.arange(3**9)[:,None]//pw)%3
op=(-V%3)@pw;rep=np.minimum(np.arange(len(V)),op)
def read(path,std):
 out=defaultdict(list)
 for ln in Path(path).read_text().splitlines():
  x=[int(y) for y in ln.split()];i,j,d,a,b=x[:5];assert d==7
  if std:assert x[5]==0
  out[i,j].append([a,b])
 return out
def normalize(P,T):
 if not len(P):return []
 W=V[np.array(P)];l=W[:,0];r=W[:,1];allvec=np.stack([l,r,(l+r)%3,(l-r)%3],axis=1)
 if T is not None:allvec=allvec@T%3
 rays=rep[allvec@pw];answer=[]
 for a,b,c,d in np.sort(rays,axis=1):answer.append((int(a),int(b),int(c),int(d)))
 assert len(answer)==len(set(answer));return sorted(answer)
a=read('nine-rank7-positives.tsv',False);b=read('standard-seven-positive.tsv',True);assert set(a)==set(b)
res=bytearray();per=[]
for m in data:
 key=(m['layout'],m['mask']);M=np.array(m['basis'],dtype=int)
 inv=gauss(np.column_stack((M,np.eye(9,dtype=int))))[0][:,9:]
 x=normalize(a.get(key,[]),None);y=normalize(b.get(key,[]),inv.T);assert x==y,(key,len(x),len(y))
 if x:
  per.append([*key,len(x)])
  for axis in x:res.extend(bytes(key));res.extend(np.array(axis,dtype='<u2').tobytes())
receipt=dict(distinct_kernels=len(res)//10,masks=len(per),per_mask=per,bytes=len(res),sha256=hashlib.sha256(res).hexdigest())
Path('original-nine-two-kernel-agreement.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
print('Each 2-dimensional original kernel agrees exactly',receipt['distinct_kernels'],receipt['sha256'])
