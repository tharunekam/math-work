import json, runpy
import numpy as np
from pathlib import Path
lib=runpy.run_path("forms-284.py")
layouts=json.loads(Path("templates-284.json").read_text())
models=[]
for s in layouts:
 n=s['ncore']; minimum=5 if s["opposite_shared"]==3 else 6
 for mask,C in enumerate(lib['delta'](s['blocks'],n)):
  for a in range(13,n+1):
   V=C
   if a==n:
    V=np.zeros((len(C)+1,n+1),dtype=np.int16);V[:-1,:-1]=C;V[-1,-1]=1
   raw=(V[:,:13]@V[:,:13].T-np.outer(V[:,a],V[:,a]))%3
   rows,rad=lib['orth'](raw)
   pos=[v for z,v in rows if z==1];neg=[v for z,v in rows if z==2]
   while len(neg)>=2:
    u=neg.pop();v=neg.pop()
    pos.extend([(u+v)%3,(u-v)%3])
   sgn=len(neg)
   diag=np.array(pos+neg,dtype=np.int16)
   rank=len(diag);w=(rank-1)//2 if rank%2 else rank//2-(sgn!=rank//2%2)
   dim=len(rad)+w
   if dim<minimum:continue
   T=np.vstack([rad,diag]); Q=T@raw@T.T%3
   assert np.array_equal(Q,np.diag([0]*len(rad)+[1]*len(pos)+[2]*len(neg)))
   rows=T@V%3
   models.append(dict(shape=s['id'],mask=mask,negative=a,n=V.shape[1],rank=rank,sgn=sgn,w=w,dim=dim,rad=len(rad),B=s['blocks'],V=rows.tolist()))
with open('max-isotropic-284.txt','w') as f:
 for d in models:
  print(*[d[k] for k in ['shape','mask','negative','n','rank','sgn','w','dim','rad']],file=f)
  for r in d['B']+d['V']:print(*r,file=f)
print("signed models to check",len(models))
