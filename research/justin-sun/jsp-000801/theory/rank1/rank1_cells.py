from rank1_menu import *
from central5_probe import signed_perms
import json,sys,time

def all_rays(A,h):
    triples=list(combinations(range(len(A)),3))
    mats=np.empty((len(triples),4,5),dtype=np.int64)
    mats[:,0,:]=h
    mats[:,1:,:]=A[triples,:]
    cof=np.zeros((len(triples),5),dtype=np.int64)
    for i in range(5):
      sub=mats[:,:,[j for j in range(5) if j!=i]]
      for p,sg in signed_perms(4):
        cof[:,i]+=((-1)**i)*sg*np.prod(sub[:,range(4),p],axis=1)
    dots=cof@np.array([E[0],*(E[k]-E[k-1] for k in range(1,5))]).T
    pos=cof[np.logical_and(np.all(dots>=0,axis=1),np.any(dots>0,axis=1))]
    neg=-cof[np.logical_and(np.all(dots<=0,axis=1),np.any(dots<0,axis=1))]
    vv=np.concatenate([pos,neg]);vv=vv//np.gcd.reduce(np.abs(vv),axis=1)[:,None]
    return np.unique(vv,axis=0)
def bitmask(b):return int.from_bytes(np.packbits(b,bitorder='little').tobytes(),'little')
def cases(h):
    m=menu(h)
    orig=[tuple(E[0]),*(tuple(E[i]-E[i-1]) for i in range(1,5))]
    pairs=[(tuple(E[t]+v),tuple(E[t]-v)) for v,t,_,_ in m]
    constraints=sorted(set(orig).union(*pairs));A=np.array(constraints,dtype=np.int64)
    R=all_rays(A,h);z=A@R.T
    nonneg=[bitmask(r>=0) for r in z];pos=[bitmask(r>0) for r in z]
    base=[constraints.index(v) for v in orig]
    pa=[tuple(constraints.index(row) for row in ids) for ids in pairs]
    good=[i for i,(p,q) in enumerate(pa) if nonneg[p]&nonneg[q]&pos[p] and nonneg[p]&nonneg[q]&pos[q]]
    cells=[]
    for cc in combinations(good,13):
      if not any(m[i][2]=='multi' for i in cc):continue
      ii=base+list({idx for i in cc for idx in pa[i]}); allowed=(1<<len(R))-1
      for i in ii:allowed&=nonneg[i]
      if all(allowed&pos[i] for i in ii):
        cells.append(tuple(cc))
    return cells,len(R)
if __name__=='__main__':
 H=hlist();out=[]
 for i,h in enumerate(H):
    a,n=cases(h);out.append(dict(h=h,choices=a,rays=n));print(i,h,len(a),'total',sum(len(t['choices']) for t in out),flush=True)
    if i%10==9 or i==len(H)-1:
      open('jsp801/theory/rank1-cells.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
