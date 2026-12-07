"""Normalize labelled projective columns up to every invertible ternary coordinate change."""
from pathlib import Path
from itertools import product
from collections import Counter
import argparse,json
import numpy as np
def key(data,rank):
 powers=3**np.arange(rank);D=np.array([[(x//p)%3 for p in powers]for x in data],dtype=np.int16)
 V=np.empty((0,rank),dtype=np.int16);ids=[];piv=[]
 for i,v in enumerate(D):
  y=v.copy()
  for p,a in zip(piv,V):y=(y-y[p]*a)%3
  nz=np.flatnonzero(y)
  if not len(nz):continue
  p=nz[0];y=y*y[p]%3;piv.append(p);V=np.vstack((V,y));ids.append(i)
  if len(ids)==rank:break
 A=np.column_stack((D[ids],np.eye(rank,dtype=np.int16)))
 for j in range(rank):
  r=j+np.flatnonzero(A[j:,j])[0];A[[j,r]]=A[[r,j]];v=A[j]*A[j,j]%3
  A=(A-A[:,j,None]*v[None,:])%3;A[j]=v
 coords=D@A[:,rank:]%3;assert np.array_equal(coords[ids],np.eye(rank,dtype=np.int16))
 signs=np.array([[1,*s]for s in product([1,2],repeat=rank-1)],dtype=np.int16);M=coords[None,:,:]*signs[:,None,:]%3
 canonical=np.minimum(M@powers,(-M%3)@powers)
 return tuple(ids),min(map(tuple,canonical.tolist()))
def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('classes',type=Path);p.add_argument('representatives',type=Path);a=p.parse_args()
 raw=a.source.read_text().splitlines();groups={}
 for i,row in enumerate(raw):
  k,g,d,*v=map(int,row.split());groups.setdefault((k,d,key(v,d)),[]).append(i)
 G=list(groups.values());a.classes.write_text(json.dumps(G,separators=(',',':'))+'\n');a.representatives.write_text(''.join(raw[g[0]]+'\n'for g in G))
 print('labelled projective orbits',len(G),'images',len(raw),'sizes',dict(Counter(map(len,G))))
if __name__=='__main__':main()
