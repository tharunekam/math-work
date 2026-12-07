"""Combine section searches only under checked projectivities of the complete weighted physical data."""
from pathlib import Path
from itertools import permutations,product
from collections import Counter,defaultdict
import numpy as np, json,itertools,sys,hashlib,struct
g=__import__('runpy').run_path('signed-layout-algebra.py');gauss=g['gauss']
pw=3**np.arange(6);V=np.arange(729)[:,None]//pw%3;op=(-V%3)@pw;rep=np.minimum(np.arange(729),op)
forms=np.flatnonzero((rep==np.arange(729))&(rep!=0));I=V@V[forms].T%3==0
signs=np.array([(1,*t) for t in product((1,2),repeat=5)],dtype=np.int16)
def read(line):
 p=list(map(int,line.split()));idx=p.pop(0);pts=np.array(p[:19]);B=np.array(p[19:43]).reshape(6,4)
 n=p[43];m=p[44+n];E=np.array(p[45+n:]).reshape(m,2)
 return idx,pts,B,E
class Item:
 def __init__(self,idx,X,B,E,w):
  self.idx,self.X,self.B,self.E,self.w=idx,X,B,E,np.array(w)
  F=I[X];
  columns=np.stack([F[np.flatnonzero(self.w==v)].sum(0) for v in (4,1,2,3)]+[F[B].all(1).sum(0),F[E].all(1).sum(0)],axis=1)
  # Encode every colored hyperplane position in a small nonnegative integer.
  self.code=(columns@np.array([1,5,45,180,900,6300])).astype(np.uint32)
  self.globalSig=hashlib.sha256(np.sort(self.code).tobytes()).digest()
  self.sig=[(w[i],int((B==i).sum()),int((E==i).sum()),hashlib.sha256(np.sort(self.code[F[i]]).tobytes()).digest()) for i in range(19)]
  self.bkey={tuple(sorted(b)) for b in B};self.ekey={tuple(sorted(e)) for e in E}
 def equal(self,other):
  if Counter(self.sig)!=Counter(other.sig):return None
  slots=[[j for j,t in enumerate(other.sig) if t==s] for s in self.sig]
  order=sorted(range(19),key=lambda i:len(slots[i]))
  basis=[order[j] for j in gauss(V[self.X[order]].T)[1]]
  src=V[self.X[basis]];U=gauss(np.column_stack((src,np.eye(6,dtype=int))))[0][:,6:]
  index=np.full(729,-1,dtype=int);index[other.X]=np.arange(19)
  for im in itertools.product(*(slots[i] for i in basis)):
   if len(set(im))!=6:continue
   dst=V[other.X[list(im)]];T=(U[None,:,:]*signs[:,None,:])@dst%3
   Y=index[rep[((V[self.X][None,:,:]@T)%3)@pw]]
   for t in np.flatnonzero((Y>=0).all(1)):
    p=Y[t]
    if len(set(p))!=19 or any(self.sig[i]!=other.sig[p[i]] for i in range(19)):continue
    if {tuple(sorted(p[b])) for b in self.B}!=other.bkey or {tuple(sorted(p[e])) for e in self.E}!=other.ekey:continue
    assert len(gauss(T[t])[1])==6
    return T[t].astype(int).tolist()
  return None
def main():
 p=sys.argv[1];prior=json.load(open(p+'-matching-orbits.json'));G=__import__('runpy').run_path('rank-six-heavy-graphs.py');src=G['unpack'](p+'-six-flat-census.json');keys=json.load(open(p+'-matching-keys.json'))
 W={(s['layout'],s['mask'],*s['kernel']):s['weights']+[3]*(19-len(s['core'])) for s in src}
 inp={v[0]:v for v in map(read,Path(p+'-matching-representatives.txt').read_text().splitlines())}
 leaders=defaultdict(list);new=[]
 for old in prior:
  i=old['representative'];lo=keys[i];item=Item(*inp[i],W[tuple(lo[:-2])])
  for candidate,num in leaders[item.globalSig]:
   mat=item.equal(candidate)
   if mat is not None:break
  else:
   num=len(new);new.append(dict(representative=i,prior=[]));leaders[item.globalSig].append((item,num));mat=np.eye(6,dtype=int).tolist()
  new[num]['prior'].append(dict(representative=i,change_of_coordinates=mat))
 print(p,'old classes',len(prior),'verified classes',len(new),'size distribution',Counter(len(v['prior']) for v in new))
 Path(p+'-intrinsic-orbits.json').write_text(json.dumps(new,separators=(',',':'))+'\n')
if __name__=='__main__':main()
