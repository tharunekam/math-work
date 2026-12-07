from itertools import combinations
from pathlib import Path
import runpy
import numpy as np
m=runpy.run_path('orthogonal-negatives.py');inv=m['inverse'];coords=m['coords'];det=m['det']
ids=set(map(int,Path('representative-ids.txt').read_text().split()));allow=Path('negative-domains.txt').read_text().splitlines()
def encode(A):
 flat=[int(A[i,j])for i in range(6)for j in range(i,6)];return sum((v==1)<<i for i,v in enumerate(flat)) | (sum((v==2)<<i for i,v in enumerate(flat))<<21)
with open('defect-two-input.tsv','w')as out:
 for i,line in enumerate(Path('positive-gram-frontier.txt').read_text().splitlines()):
  graph,word,dim,r,*pos=map(int,line.split())
  if i not in ids or r!=5:continue
  C=coords[pos].T@coords[pos]%3
  I=next(k for k in combinations(range(7),5)if det(C[np.ix_(k,k)]));R=C[np.ix_(I,I)];Q=inv(R)
  G=np.zeros((6,6),dtype=np.int16);G[:5,:5]=R
  ix,*domain=map(int,allow[i].split());assert ix==i
  print(i,graph,word,encode(G),len(domain),file=out)
  for u in domain:
   x=coords[u].copy();proj=x[list(I)]@Q@C[list(I),:]%3;rem=(x-proj)%3
   if not rem.any():group=0;v=np.array([*x[list(I)],0],dtype=np.int16)
   else:
    if rem[np.flatnonzero(rem)[0]]==2:x=-x%3;rem=-rem%3
    group=int(rem@3**np.arange(7));v=np.array([*x[list(I)],1],dtype=np.int16)
   print(u,group,encode(np.outer(v,v)%3),file=out)
